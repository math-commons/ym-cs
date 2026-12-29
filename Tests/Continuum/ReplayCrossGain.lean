import LeanChecker
open Lean
#eval do
  replayFromImports `CrossGain
  IO.println "replayed CrossGain"
