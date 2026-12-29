import LeanChecker
open Lean
#eval do
  replayFromImports `CrossDecay
  IO.println "replayed CrossDecay"
