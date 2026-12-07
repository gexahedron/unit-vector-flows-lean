import Lean.Elab.Import
import Lean.Data.Json
open Lean
def main : IO Unit := do
  let input ← IO.getStdin
  let output ← IO.getStdout
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    let path := line.trimAscii.toString
    let source ← IO.FS.readFile path
    let (imports, _, messages) ← Lean.Elab.parseImports source (some path)
    let result := Json.mkObj [
      ("ok", toJson (!messages.hasErrors)),
      ("imports", Json.arr (imports.map fun i => toJson i.module.toString))]
    output.putStrLn result.compress
    output.flush
