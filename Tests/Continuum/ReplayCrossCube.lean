import LeanChecker
open Lean
#eval do
  replayFromImports `CrossCube
  IO.println "replayed CrossCube"
