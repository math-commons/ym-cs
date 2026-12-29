import LeanChecker
open Lean
#eval do
  replayFromImports `MatchContinuum
  IO.println "replayed MatchContinuum"
