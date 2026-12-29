import LeanChecker
open Lean
#eval do
  replayFromImports `CrossUncentered
  IO.println "replayed CrossUncentered"
