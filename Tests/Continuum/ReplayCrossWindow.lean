import LeanChecker
open Lean
#eval do
  replayFromImports `CrossWindow
  IO.println "replayed CrossWindow"
