import LeanChecker
open Lean
#eval do
  replayFromImports `CrossTensor
  IO.println "replayed CrossTensor"
