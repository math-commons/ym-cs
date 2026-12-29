import LeanChecker
open Lean
#eval do
  replayFromImports `CrossTransfer
  IO.println "replayed CrossTransfer"
