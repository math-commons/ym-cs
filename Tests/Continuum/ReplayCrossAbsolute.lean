import LeanChecker
open Lean
#eval do
  replayFromImports `CrossAbsolute
  IO.println "replayed CrossAbsolute"
