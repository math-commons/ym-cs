import LeanChecker
open Lean
#eval do
  replayFromImports `CrossTwins
  IO.println "replayed CrossTwins"
