import LeanChecker
open Lean
#eval do
  replayFromImports `CrossRelative
  IO.println "replayed CrossRelative"
