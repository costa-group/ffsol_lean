import AlejandroPlayground.Parser
import AlejandroPlayground.Program

/-- Parse and verify a certificate from a file. -/
def checkCertificate (input : String) : IO UInt32 := do
  IO.println s!"Parsing {input}..."

  let initialState ← ParserM.fromFile input
  let (prog, _) ← StateT.run parseProgram initialState

  IO.println "Checking certificate..."

  if Explanations.checkFinal
      prog.context
      prog.conclusion
      prog.explanations then
    IO.println "Certificate verified successfully."
    return 0
  else
    IO.println "Invalid certificate."
    return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | [input] =>
    try
      checkCertificate input
    catch e =>
      IO.eprintln s!"Error: {e}"
      return 2
  | _ =>
    let path ← IO.appPath
    let name := path.fileName.getD path.toString
    IO.eprintln s!"Usage: {name} <input-file>"
    return 2
