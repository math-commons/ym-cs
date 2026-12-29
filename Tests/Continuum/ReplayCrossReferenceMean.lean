import LeanChecker
open Lean
#eval do
  replayFromImports `CrossReferenceMean
  IO.println "replayed CrossReferenceMean"
