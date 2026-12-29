import LeanChecker
open Lean
#eval do
  replayFromImports `YMCSCollection
  IO.println "replayed YMCSCollection"
