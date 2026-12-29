import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSparse
  IO.println "replayed CrossSparse"
