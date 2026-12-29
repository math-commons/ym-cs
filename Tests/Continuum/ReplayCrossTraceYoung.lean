import LeanChecker
open Lean
#eval do
  replayFromImports `CrossTraceYoung
  IO.println "replayed CrossTraceYoung"
