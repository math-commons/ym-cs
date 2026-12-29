import LeanChecker
open Lean
#eval do
  replayFromImports `CrossPlane
  IO.println "replayed CrossPlane"
