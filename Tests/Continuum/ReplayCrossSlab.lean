import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSlab
  IO.println "replayed CrossSlab"
