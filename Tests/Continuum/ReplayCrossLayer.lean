import LeanChecker
open Lean
#eval do
  replayFromImports `CrossLayer
  IO.println "replayed CrossLayer"
