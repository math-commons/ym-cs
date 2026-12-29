import LeanChecker
open Lean
#eval do
  replayFromImports `CrossOpposite
  IO.println "replayed CrossOpposite"
