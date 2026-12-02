import AlejandroPlayground.Lexer
import AlejandroPlayground.Syntax
import AlejandroPlayground.Semantics
import AlejandroPlayground.Program

/- Parser state, which include a Lexer and a lookahead tokens buffer -/
structure ParserState where
  lexer : Lexer
  buffer : List TokenInfo -- Lookahead buffer for tokens, should use queue later

/- The Parser Monad -/
abbrev ParserM (α : Type) := StateT ParserState IO α

/- Initialize the parser from a file -/
def ParserM.fromFile (path : System.FilePath) : IO ParserState := do
  let lexer ← Lexer.fromFile path
  return ⟨ lexer, [] ⟩

/- Make sure we have at least 'n' tokens in the lookahead buffer -/
partial def fillBuffer (n : Nat) : ParserM Unit := do
  let st ← get
  if st.buffer.length >= n then
    return ()
  else
    let (tk, newLexer) ← liftM (st.lexer.nextToken)
    if tk.token == Token.eof then
      -- If EOF, simply don't add more (or add EOF markers if you prefer)
      set { st with lexer := newLexer, buffer := st.buffer ++ [tk] }
    else
      set { st with lexer := newLexer, buffer := st.buffer ++ [tk] }
      fillBuffer n

/- Peek at the k-th token ahead (0 = immediate next token) -/
def peekToken (k : Nat := 0) : ParserM TokenInfo := do
  fillBuffer (k + 1)
  let st ← get
  match st.buffer[k]? with
  | some tk => return tk
  | none    => return ⟨ Token.eof, st.lexer.col, st.lexer.row ⟩  -- No more tokens

/- Consume the next token -/
def advance : ParserM TokenInfo := do
  fillBuffer 1
  let st ← get
  match st.buffer with
  | tk :: rest =>
      set { st with buffer := rest }
      return tk
  | [] => return ⟨ Token.eof, st.lexer.col, st.lexer.row ⟩ -- No more tokens

/- Consume the next token, ensuring it matches the expected token. -/
def expectToken (expected : Token) : ParserM Unit := do
  let tk ← advance
  if tk.token != expected then
    throw (IO.userError s!"Expected {expected}, got {tk}")

def parsePrime : ParserM pConfig := do
  let tk ← advance
  match tk.token with
  | Token.prime =>
    let tk2 ← advance
    match tk2.token with
    | Token.natural p =>
      if hp : p.Prime then
        return {
          p := p
          p_prime := hp
        }
      else
        throw (IO.userError s!"Expected a prime number, got {p}")
    | _ => throw (IO.userError s!"Expected a number after 'prime', got {tk2.token}")
  | _ => throw (IO.userError s!"Expected 'prime' keyword, got {tk.token}")

def parseInteger : ParserM Int := do
  let tk ← peekToken
  if tk.token == .minus then
    let _ ← advance
    let n ← advance
    match n.token with
    | Token.natural n => return -(Int.ofNat n)
    | _ => throw (IO.userError s!"Expected a number, got {n.token}")
  else
    let n ← advance
    match n.token with
    | Token.natural n => return Int.ofNat n
    | _ => throw (IO.userError s!"Expected a number, got {n.token}")

def parseNatural : ParserM Nat := do
  let tk ← advance
  match tk.token with
  | .natural n => return n
  | _ => throw (IO.userError s!"Expected a natural number, got {tk}")

mutual

/- base ::= natural | variable | "(" expr ")" -/
partial def parseBase {pc : pConfig} : ParserM (Expr pc) := do
  let tk ← advance
  match tk.token with
  | .natural n => return Expr.const (↑n)
  | .var n => return Expr.var n
  | .lparen =>
    let e ← parseExpr (pc := pc)
    expectToken .rparen
    return e
  | _ =>
    throw (IO.userError s!"Expected an expression, got {tk}")

/- power ::= base [ "^" natural ] -/
partial def parsePower {pc : pConfig} : ParserM (Expr pc) := do
  let base ← parseBase (pc := pc)
  let tk ← peekToken
  if tk.token == .pow then
    expectToken .pow
    let n ← parseNatural
    return Expr.powToMul base n
  else
    return base

/- factor ::= "-" factor | power -/
partial def parseFactor {pc : pConfig} : ParserM (Expr pc) := do
  let tk ← peekToken
  match tk.token with
  | .minus =>
    expectToken .minus
    let tk ← peekToken
    match tk.token with
    | .natural n =>
      let _ ← advance
      let tk ← peekToken
      if tk.token == .pow then
        expectToken .pow
        let exponent ← parseNatural
        return Expr.neg (Expr.powToMul (Expr.const (↑n)) exponent)
      else
        return Expr.const (-(↑n))
    | _ =>
      let e ← parseFactor (pc := pc)
      return Expr.neg e
  | _ => parsePower (pc := pc)

/- term ::= factor { "*" factor } -/
partial def parseTerm {pc : pConfig} : ParserM (Expr pc) := do
  let mut lhs ← parseFactor (pc := pc)
  repeat
    let tk ← peekToken
    match tk.token with
    | .mult =>
      expectToken .mult
      let rhs ← parseFactor (pc := pc)
      lhs := Expr.mul lhs rhs
    | _ => break
  return lhs

/- expr ::= term { ("+" | "-") term } -/
partial def parseExpr {pc : pConfig} : ParserM (Expr pc) := do
  let mut lhs ← parseTerm (pc := pc)
  repeat
    let tk ← peekToken
    match tk.token with
    | .plus =>
      expectToken .plus
      let rhs ← parseTerm (pc := pc)
      lhs := Expr.add lhs rhs
    | .minus =>
      expectToken .minus
      let rhs ← parseTerm (pc := pc)
      lhs := Expr.add lhs (Expr.neg rhs)
    | _ => break
  return lhs

end

def parseAtom {pc : pConfig} : ParserM (Clause pc) := do
  let tk ← peekToken 0
  match tk.token with
  | Token.range =>
    let _ ← advance -- consume 'range'
    let tk2 ← advance
    if tk2.token != Token.lparen then
      throw (IO.userError s!"Expected '(' after 'range', got {tk2.token}")
    let expr ← parseExpr
    let tk2 ← advance
    if tk2.token != Token.semicolon then
      throw (IO.userError s!"Expected ';' after expression in 'range', got {tk2.token}")
    let lTk ← parseInteger
    let tk2 ← advance
    if tk2.token != Token.semicolon then
      throw (IO.userError s!"Expected ';' after lower bound in 'range', got {tk2.token}")
    let uTk ← parseInteger
    let tk2 ← advance
    if tk2.token != Token.rparen then
      throw (IO.userError s!"Expected ')' after upper bound in 'range', got {tk2.token}")
    return (Clause.cstr (Cstr.range expr lTk uTk))
  | _ =>
    let expr ← parseExpr
    let tk2 ← advance
    match tk2.token with
    | Token.eq =>
      let expr2 ← parseExpr
      match expr2 with
      | Expr.const n => if n = 0 then return (Clause.cstr (Cstr.eqz expr))
                        else return (Clause.cstr (Cstr.eq expr expr2))
      | _ =>  return (Clause.cstr (Cstr.eq expr expr2))
    | Token.neq =>
      let expr2 ← parseExpr
      match expr2 with
      | Expr.const n => if n = 0 then return (Clause.cstr (Cstr.nez expr))
                        else return (Clause.cstr (Cstr.ne expr expr2))
      | _ => return (Clause.cstr (Cstr.ne expr expr2))
    | _ => throw (IO.userError s!"Expected '=' or '!=' after expression, got {tk2.token}")

partial def parseAssumption {pc : pConfig} : ParserM (Clause pc) := do
  let atom ← parseAtom (pc := pc)
  let tk ← peekToken
  if tk.token == .or then
    expectToken .or
    let rhs ← parseAssumption (pc := pc)
    return .or atom rhs
  else
    return atom

/- Parse the context section. -/
partial def parseContext {pc : pConfig} : ParserM (Ctx pc) := do
  expectToken .context
  let rec loop (acc : Ctx pc) : ParserM (Ctx pc) := do
    let tk ← peekToken
    match tk.token with
    | .explanations =>
      return acc.reverse
    | .eof =>
      throw (IO.userError s!"Unexpected EOF while parsing context")
    | _ =>
      let assumption ← parseAssumption (pc := pc)
      expectToken .semicolon
      loop (assumption :: acc)
  loop []

/- Parse a parenthesized sequence of elements. -/
def parseParenList {α : Type}
    (parseItem : ParserM α) : ParserM (List α) := do
  expectToken .lparen
  let mut acc : List α := []
  repeat
    let tk ← peekToken
    if tk.token == .rparen then
      break
    let item ← parseItem
    acc := item :: acc
  expectToken .rparen
  return acc.reverse

/- Parse a single explanation. -/
def parseExplanation {pc : pConfig} :
    ParserM (Explanations.Step pc) := do
  let tk ← advance
  let Token.rule r := tk.token
    | throw (IO.userError s!"Expected a rule identifier, got {tk}")
  let params ← parseParenList parseInteger
  let premises ← parseParenList parseNatural
  match r, params, premises with
  -- R1: Eq zero
  | 1, [], [i] =>
    return .eqZero i
  -- R2: Distrib
  | 2, [], [i] =>
    return .distrib i
  -- R3: Distrib eq zero
  | 3, [], [i] =>
    return .distribEqZero i
  -- R4: Lightweight conflict
  | 4, [], [i, j] =>
    return .lightweightConflict i j
  -- R5: Domain propagation
  | 5, [b], [i] =>
    return .domainPropagation i (b : ZMod pc.p)
  -- R6: Monomial zero
  | 6, [], [i, j] =>
    return .monomialZero i j
  -- R7: Monomial value
  | 7, [], i :: is =>
    return .monomialValue i is
  -- R8: Equivalence
  | 8, [], is =>
    match is.reverse with
    | j :: i :: eqs =>
      return .equivalence eqs.reverse i j
    | _ =>
      throw (IO.userError s!"R8 requires at least two premises at {tk}")
  -- R9: Binary
  | 9, [], [i] =>
    return .binary i
  -- R10: Constant
  | 10, [], [i] =>
    return .constant i
  -- R11: Merge roots
  | 11, [], [i, j] =>
    return .mergeRoots i j
  -- R12: Exp
  | 12, [k], [i] =>
    if k < 0 then
      throw (IO.userError s!"R12 requires a non-negative exponent at {tk}")
    else
      return .exp i k.toNat
  -- R13: Mult
  | 13, [], [i, j] =>
    return .mult i j
  -- R14: Sum
  | 14, [], [i, j] =>
    return .sum i j
  -- R15: Known roots
  | 15, [], [i, j] =>
    return .knownRoots i j
  -- R16: Update signal bounds
  | 16, [], [i, j] =>
    return .updateSignalBounds i j
  | _, _, _ =>
    throw (IO.userError s!"Invalid explanation for R{r}: parameters {repr params},
                        premises {repr premises}, at row {tk.row}, column {tk.col}")

partial def parseExplanations {pc : pConfig} : ParserM (List (Explanations.Step pc)) := do
  expectToken .explanations
  let rec loop (acc : List (Explanations.Step pc)) : ParserM (List (Explanations.Step pc)) := do
    let tk ← peekToken
    match tk.token with
    | .conclusion =>
      return acc.reverse
    | .eof =>
      throw (IO.userError s!"Unexpected EOF while parsing explanations")
    | _ =>
      let explanation ← parseExplanation (pc := pc)
      expectToken .semicolon
      loop (explanation :: acc)
  loop []

partial def parseConclusion {pc : pConfig} : ParserM (Clause pc) := do
  expectToken .conclusion
  let conclusion ← parseAssumption (pc := pc)
  return conclusion

/- program ::= prime context explanations conclusion -/
def parseProgram : ParserM Program := do
  let pc ← parsePrime
  let ctx ← parseContext (pc := pc)
  let steps ← parseExplanations (pc := pc)
  let conclusion ← parseConclusion (pc := pc)
  expectToken .eof
  return {
    pc := pc
    context := ctx
    explanations := steps
    conclusion := conclusion
  }
