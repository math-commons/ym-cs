import LeanChecker
open Lean
#eval do
  replayFromImports `CrossFinite
  IO.println "replayed CrossFinite"
