import LeanChecker
open Lean
#eval do
  replayFromImports `CrossCollapse
  IO.println "replayed CrossCollapse"
