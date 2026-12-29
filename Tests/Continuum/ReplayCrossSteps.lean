import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSteps
  IO.println "replayed CrossSteps"
