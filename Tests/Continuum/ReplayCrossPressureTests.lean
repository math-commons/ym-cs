import LeanChecker
open Lean
#eval do
  replayFromImports `CrossPressureTests
  IO.println "replayed CrossPressureTests"
