import LeanChecker
open Lean
#eval do
  replayFromImports `CurrentShift
  IO.println "replayed CurrentShift"
