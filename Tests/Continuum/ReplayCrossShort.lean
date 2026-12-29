import LeanChecker
open Lean
#eval do
  replayFromImports `CrossShort
  IO.println "replayed CrossShort"
