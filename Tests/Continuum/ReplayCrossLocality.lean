import LeanChecker
open Lean
#eval do
  replayFromImports `CrossLocality
  IO.println "replayed CrossLocality"
