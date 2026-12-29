import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSlice
  IO.println "replayed CrossSlice"
