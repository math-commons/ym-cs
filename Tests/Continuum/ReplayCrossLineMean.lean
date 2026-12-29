import LeanChecker
open Lean
#eval do
  replayFromImports `CrossLineMean
  IO.println "replayed CrossLineMean"
