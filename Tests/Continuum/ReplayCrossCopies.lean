import LeanChecker
open Lean
#eval do
  replayFromImports `CrossCopies
  IO.println "replayed CrossCopies"
