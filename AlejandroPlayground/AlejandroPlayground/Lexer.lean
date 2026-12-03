import Init.System.IO

/- A structure to keep track of the lexer's state, including a buffer,
 position, and error reporting information -/
structure Lexer where
  handle : IO.FS.Handle -- Where we read from (file handle)
  buffer : String       -- Buffer of text read from the file
  pos    : Nat          -- We store position strictly as a Nat
  row    : Nat          -- For error reporting: current row number
  col    : Nat          -- For error reporting: current column number
  pending : ByteArray := ByteArray.empty -- For handling multi-byte characters at the end of the buffer

/- Create a Lexer from a file path -/
def Lexer.fromFile (path : System.FilePath) : IO Lexer := do
  let h ← IO.FS.Handle.mk path IO.FS.Mode.read
  return {
    handle := h,
    buffer := "",
    pos := 0,
    row := 1,
    col := 1
  }

def Lexer.incrementalUTF8 (arr : ByteArray) : Option (String × ByteArray) := do
  match String.fromUTF8? arr with
  | some str => return (str, ByteArray.empty)
  | none =>
    for i in [1:4] do
      if i ≤ arr.size then
        let split := arr.size - i
        let pfx := arr.extract 0 split
        let sfx := arr.extract split arr.size
        match String.fromUTF8? pfx with
        | some str => return (str, sfx)
        | none => continue
    return ← none

/- This function ensures that the lexer has data to read -/
partial def Lexer.ensureData (st : Lexer) : IO (Bool × Lexer) := do
  if st.pos < st.buffer.utf8ByteSize then -- if we still have data in the buffer
    return (true, st)
  else  -- we don't have data, try to read more
    let moreBytes ← st.handle.read 4096 -- Read the next 4KB chunk
    if moreBytes.isEmpty then
      if st.pending.isEmpty then return (false, st) -- EOF reached and no pending bytes
      else throw (.userError "Incomplete UTF-8 sequence at EOF.") -- We have pending bytes but no more data, this is an error

    -- very silly to avoid concat
    let moreBytes := if st.pending.isEmpty then moreBytes else st.pending ++ moreBytes

    match incrementalUTF8 moreBytes with
    | some (moreText, pending) =>
      let st' := { st with
        buffer := moreText
        pos := 0
        pending := pending
      }
      if moreText.isEmpty then
        st'.ensureData
      else
        return (true, st')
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
    let (newRow, newCol) := if c == '\n' then (st.row + 1, 1) else (st.row, st.col + 1) -- Update row/col
    return (some c, { st with
      pos := newPosNat,
      row := newRow,
      col := newCol
    })
  else
    return (none, st)


/-- Advances within the current buffer while the predicate holds. -/
private partial def Lexer.scanBuffer (st : Lexer) (pred : Char → Bool) : Lexer :=
  let bufSize := st.buffer.utf8ByteSize

  let rec loop (p l c : Nat) : Nat × Nat × Nat :=
    if p < bufSize then
      let char := String.Pos.Raw.get st.buffer (String.Pos.Raw.mk p)
      if pred char then
        let ⟨nextP⟩ :=
          String.Pos.Raw.next st.buffer (String.Pos.Raw.mk p)
        let (newRow, newCol) :=
          if char == '\n' then (l + 1, 1)
          else (l, c + 1)
        loop nextP newRow newCol
      else
        (p, l, c)
    else
      (p, l, c)

  let (endPos, finalRow, finalCol) :=
    loop st.pos st.row st.col

  { st with pos := endPos, row := finalRow, col := finalCol }

partial def Lexer.scanWhile (st : Lexer)
    (pred : Char → Bool) (acc : String := "") :
    IO (String × Lexer) := do

  let (hasData, st) ← st.ensureData
  if not hasData then
    return (acc, st)

  let startPos := st.pos
  let st' := st.scanBuffer pred

  let chunk := String.Pos.Raw.extract
    st.buffer
    (String.Pos.Raw.mk startPos)
    (String.Pos.Raw.mk st'.pos)

  let currentWord := acc ++ chunk

  if st'.pos == st'.buffer.utf8ByteSize then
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

/-- Advances within the current buffer while the predicate holds. -/
private partial def Lexer.scanBuffer (st : Lexer)
    (pred : Char → Bool) : Lexer :=
  let bufSize := st.buffer.utf8ByteSize

  let rec loop (p l c : Nat) : Nat × Nat × Nat :=
    if p < bufSize then
      let char := String.Pos.Raw.get st.buffer (String.Pos.Raw.mk p)
      if pred char then
        let ⟨nextP⟩ :=
          String.Pos.Raw.next st.buffer (String.Pos.Raw.mk p)
        let (newRow, newCol) :=
          if char == '\n' then (l + 1, 1)
          else (l, c + 1)
        loop nextP newRow newCol
      else
        (p, l, c)
    else
      (p, l, c)

  let (endPos, finalRow, finalCol) :=
    loop st.pos st.row st.col

  { st with pos := endPos, row := finalRow, col := finalCol }

/-- Skip whitespace characters -/
partial def Lexer.skipWhitespace (st : Lexer) : IO Lexer := do
  let (hasData, st) ← st.ensureData -- ensure we have data to read
  if not hasData then return st -- No more data, return what we have

  -- Update state with the values we already calculated
  let st' := scanBuffer st Char.isWhitespace

  -- If the loop stopped because it has reached the end, we try call recursively
  -- to read more data and continue scanning.
  if st'.pos == st'.buffer.utf8ByteSize then
    skipWhitespace st'
  else
    return st'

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
