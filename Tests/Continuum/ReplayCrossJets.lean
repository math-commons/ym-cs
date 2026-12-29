import LeanChecker
open Lean
#eval do
  replayFromImports `CrossJets
  IO.println "replayed CrossJets"
