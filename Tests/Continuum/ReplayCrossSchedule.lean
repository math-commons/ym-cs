import LeanChecker
open Lean
#eval do
  replayFromImports `CrossSchedule
  IO.println "replayed CrossSchedule"
