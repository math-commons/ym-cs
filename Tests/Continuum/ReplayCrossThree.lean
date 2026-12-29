import LeanChecker
open Lean
#eval do
  replayFromImports `CrossThree
  IO.println "replayed CrossThree"
