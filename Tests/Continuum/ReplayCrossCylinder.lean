import LeanChecker
open Lean
#eval do
  replayFromImports `CrossCylinder
  IO.println "replayed CrossCylinder"
