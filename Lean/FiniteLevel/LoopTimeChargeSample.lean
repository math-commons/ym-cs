import LoopTimeChargePolyBound
/-!
# Physical fields with an auxiliary compact Haar frame
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

abbrev Sample (N : Shape) := Field N × Line N
abbrev lawSample (N : Shape) := (prior N).prod (upright N)

variable (e : (N 2).val = n+1)
def source (b : Sample N) := Plane.links e b.1
def stream (b : Sample N) := line e b.1
def frame (b : Sample N) := follow b.2 (stream e b)
def loop (b : Sample N) := closing b.2 (stream e b)

lemma source_cont : Continuous (source e) :=
  (slices_cont e).fst.comp continuous_fst

lemma stream_cont : Continuous (stream e) :=
  (slices_cont e).snd.comp continuous_fst

lemma frame_cont : Continuous (frame e) :=
  follow_cont.comp (continuous_snd.prodMk (stream_cont e))

lemma loop_cont : Continuous (loop e) :=
  (closing_cont (G:=Line N) (n:=n)).comp (f:=fun b : Sample N => (b.2,stream e b))
    (continuous_snd.prodMk (stream_cont e))

end Charge

#print axioms Charge.source_cont
#print axioms Charge.stream_cont
#print axioms Charge.frame_cont
#print axioms Charge.loop_cont

end YMCS.Torus.WilsonLoop.Time
