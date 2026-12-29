import LeanChecker
open Lean
#eval do
  replayFromImports `CrossShear
  IO.println "replayed CrossShear"
