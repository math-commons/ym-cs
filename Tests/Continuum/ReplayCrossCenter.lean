import LeanChecker
open Lean
#eval do
  replayFromImports `CrossCenter
  IO.println "replayed CrossCenter"
