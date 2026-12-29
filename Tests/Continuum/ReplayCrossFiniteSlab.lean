import LeanChecker
open Lean
#eval do
  replayFromImports `CrossFiniteSlab
  IO.println "replayed CrossFiniteSlab"
