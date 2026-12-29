import LeanChecker
open Lean
#eval do
  replayFromImports `CrossPolarTest
  IO.println "replayed CrossPolarTest"
