import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSlabCubes
  IO.println "replayed CrossSlabCubes"
