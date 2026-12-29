import LeanChecker
open Lean
#eval do
  replayFromImports `CrossRowSigns
  IO.println "replayed CrossRowSigns"
