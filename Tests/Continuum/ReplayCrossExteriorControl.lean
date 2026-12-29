import LeanChecker
open Lean
#eval do
  replayFromImports `CrossExteriorControl
  IO.println "replayed CrossExteriorControl"
