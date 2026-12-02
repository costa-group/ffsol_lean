import Init.System.IO

/- A structure to keep track of the lexer's state, including a buffer,
 position, and error reporting information -/
structure Lexer where
  handle : IO.FS.Handle -- Where we read from (file handle)
  buffer : String       -- Buffer of text read from the file
  pos    : Nat          -- We store position strictly as a Nat
  row    : Nat          -- For error reporting: current row number
  col    : Nat          -- For error reporting: current column number

/- Create a Lexer from a file path -/
def Lexer.fromFile (path : System.FilePath) : IO Lexer := do
  let h ← IO.FS.Handle.mk path IO.FS.Mode.read
  return {
    handle := h,
    buffer := "",
    pos := 0,
    row := 1,
    col := 0
  }

/- This function ensures that the lexer has data to read -/
def Lexer.ensureData (st : Lexer) : IO (Bool × Lexer) := do
  if st.pos < st.buffer.utf8ByteSize then -- if we still have data in the buffer
    return (true, st)
  else  -- we don't have data, try to read more
    let moreBytes ← st.handle.read 4096 -- Read the next 4KB chunk
    if moreBytes.isEmpty then
      return (false, st)
    else -- convert bytes to string and update the buffer
      match String.fromUTF8? moreBytes with
      | some moreText =>
          return (true, { st with buffer := moreText, pos := 0 })
      | none =>
        throw (.userError "Tried to read from handle containing non UTF-8 data.")

/- Peek at the next character without consuming it, and update the
   lexer state if necessary (needed if we had to read more data
   into the buffer)
-/
def Lexer.peek (st : Lexer) : IO (Option Char × Lexer) := do
  let (hasData, st) ← st.ensureData -- ensure we have data to read
  if hasData then
    return (some (String.Pos.Raw.get st.buffer ⟨st.pos⟩), st)
  else
    return (none, st)

/- Consume the next character and update the lexer's state -/
def Lexer.next (st : Lexer) : IO (Option Char × Lexer) := do
  let (hasData, st) ← st.ensureData -- ensure we have data to read
  if hasData then
    let c := String.Pos.Raw.get st.buffer ⟨st.pos⟩ -- Get the current character
    let ⟨newPosNat⟩ := String.Pos.Raw.next st.buffer ⟨st.pos⟩ -- Move to the next position
    let (newRow, newCol) := if c == '\n' then (st.row + 1, 0) else (st.row, st.col + 1) -- Update row/col
    return (some c, { st with
      pos := newPosNat,
      row := newRow,
      col := newCol
    })
  else
    return (none, st)


/- Scan characters while the predicate holds -/
partial def Lexer.scanWhile (st : Lexer) (pred : Char → Bool) (acc : String := "") : IO (String × Lexer) := do
  let (hasData, st) ← st.ensureData -- ensure we have data to read
  if not hasData then return (acc, st) -- No more data, return what we have

  let bufSize := st.buffer.utf8ByteSize
  let startPos := st.pos

  -- A loop that advances 'p' while the predicate holds, and updates 'l' and 'c' accordingly.
  let rec loop (p : Nat) (l : Nat) (c : Nat) : Nat × Nat × Nat :=
    if p < bufSize then
      let char := String.Pos.Raw.get st.buffer (String.Pos.Raw.mk p)
      if pred char then
        let ⟨nextP⟩ := String.Pos.Raw.next st.buffer (String.Pos.Raw.mk p)
        let (newRow, newCol) := -- update col/row
          if char == '\n' then (l + 1, 0) else (l, c + 1)
        loop nextP newRow newCol -- keep matching
      else
        (p, l, c) -- Predicate failed, return current state
    else
      (p, l, c) -- End of buffer, return current state

  -- Run the loop
  let (endPos, finalRow, finalCol) := loop startPos st.row st.col

  -- Extract the string
  let chunk := String.Pos.Raw.extract st.buffer (String.Pos.Raw.mk startPos) (String.Pos.Raw.mk endPos)

  -- Append to accumulator if we had one (e.g., from a previous buffer). This is important for tokens
  -- that span across buffer boundaries, it should not happen often, so we do not append often.
  let currentWord := if acc.isEmpty then chunk else acc ++ chunk

  -- Update state with the values we already calculated
  let st' := { st with pos := endPos, row := finalRow, col := finalCol }

  -- If the loop stopped because it has reached the end, we try call recursively
  -- to read more data and continue scanning.
  if endPos == bufSize then
    scanWhile st' pred currentWord
  else
    return (currentWord, st')

/- Token definitions. It includes all possible tokens in the language -/
inductive Token where
  | natural : Nat → Token   -- natural number, e.g., 123
  | var : Nat → Token  -- variable, e.g., x1, x25, we just need the identifier
  | rule : Nat → Token -- rule, e.g., R1, R25, we just need the identifier

  -- Keywords
  | prime
  | context
  | explanations
  | conclusion

  -- Symbols
  | lparen
  | rparen
  | semicolon

  -- Expression symbols
  | plus
  | minus
  | mult
  | pow

  -- Constraint symbols
  | eq
  | range
  | neq
  | or

  -- End of file
  | eof
  deriving Repr, BEq, Inhabited

/- Convert a token to its string representation -/
/- Convert a token to its string representation -/
def Token.toString (tk : Token) : String :=
  match tk with
  | .natural n    => s!"{n} (natural)"
  | .var v        => s!"x{v} (variable)"
  | .rule r       => s!"R{r} (rule)"

  -- Keywords
  | .prime        => "'prime' (keyword)"
  | .context      => "'context' (keyword)"
  | .explanations => "'explanations' (keyword)"
  | .conclusion   => "'conclusion' (keyword)"

  -- Symbols
  | .lparen       => "'(' (symbol)"
  | .rparen       => "')' (symbol)"
  | .semicolon    => "';' (symbol)"

  -- Expression symbols
  | .plus         => "'+' (operator)"
  | .minus        => "'-' (operator)"
  | .mult         => "'*' (operator)"
  | .pow          => "'^' (operator)"

  -- Constraint symbols
  | .eq           => "'=' (operator)"
  | .neq          => "'!=' (operator)"
  | .or           => "'or' (operator)"
  | .range        => "'range' (operator)"

  -- End of file
  | .eof          => "<EOF>"

/- Register ToString instance for Token -/
instance : ToString Token where
  toString := Token.toString

/- Token information, including its position in the source code -/
structure TokenInfo where
  token : Token
  col: Nat
  row : Nat
  deriving Repr, Inhabited

/- Convert token information to its string representation -/
def TokenInfo.toString (info : TokenInfo) : String :=
  s!"{info.token} at row {info.row}, column {info.col}"

/- Register ToString instance for TokenInfo -/
instance : ToString TokenInfo where
  toString := TokenInfo.toString

/-- Skip whitespace characters -/
def Lexer.skipWhitespace (st : Lexer) : IO Lexer := do
  let (_, st) ← st.scanWhile Char.isWhitespace
  return st

/- Main Tokenizer: Converts the char-stream into a token.

   In principle, it is like a DFA that is the product of all DFAs for
   different token types. -/
def Lexer.nextToken (st : Lexer) : IO (TokenInfo × Lexer) := do
  let st ← st.skipWhitespace
  let col := st.col
  let row := st.row
  let (optChar, st) ← st.next

  match optChar with
  | none => return (⟨ Token.eof, col, row ⟩, st)
  | some c =>
    match c with
    | '(' => return (⟨ Token.lparen, col, row ⟩, st)
    | ')' => return (⟨ Token.rparen, col, row ⟩, st)
    | ';' => return (⟨ Token.semicolon, col, row ⟩, st)
    | '+' => return (⟨ Token.plus, col, row ⟩, st)
    | '-' => return (⟨ Token.minus, col, row ⟩, st)
    | '*' => return (⟨ Token.mult, col, row ⟩, st)
    | '^' => return (⟨ Token.pow, col, row ⟩, st)
    | '=' => return (⟨ Token.eq, col, row ⟩, st)
    | '!' =>
      let (optChar, st) ← st.next
      if optChar == some '=' then
        return (⟨ Token.neq, col, row ⟩, st)
      else
        throw (.userError s!"Expected '=' after '!' at row {row}, column {col}")

    | _ =>
      -- Natural numbers
      if c.isDigit then
        let (s, st) ← st.scanWhile Char.isDigit (String.singleton c)
        let some n := s.toNat?
          | throw (.userError s!"Invalid natural number at row {row}, column {col}")
        return (⟨ Token.natural n, col, row ⟩, st)

      -- Keywords, variables and rules
      else if c.isAlpha then
        let (s, st) ← st.scanWhile Char.isAlphanum (String.singleton c)

        match s with
        | "prime"        => return (⟨ Token.prime, col, row ⟩, st)
        | "context"      => return (⟨ Token.context, col, row ⟩, st)
        | "explanations" => return (⟨ Token.explanations, col, row ⟩, st)
        | "conclusion"   => return (⟨ Token.conclusion, col, row ⟩, st)
        | "or"           => return (⟨ Token.or, col, row ⟩, st)
        | "range"        => return (⟨ Token.range, col, row ⟩, st)

        | _ =>
          -- Variables
          if c == 'x' then
            let some id := (s.drop 1).toNat?
              | throw (.userError s!"Invalid variable identifier '{s}' at row {row}, column {col}")
            return (⟨ Token.var id, col, row ⟩, st)

          -- Rules
          else if c == 'R' then
            let some id := (s.drop 1).toNat?
              | throw (.userError s!"Invalid rule identifier '{s}' at row {row}, column {col}")
            return (⟨ Token.rule id, col, row ⟩, st)

          else
            throw (.userError s!"Unknown identifier '{s}' at row {row}, column {col}")

      else
        throw (.userError s!"Unexpected character '{c}' at row {row}, column {col}")
