import LeanChecker
open Lean
#eval do
  replayFromImports `CrossDiameter
  IO.println "replayed CrossDiameter"
