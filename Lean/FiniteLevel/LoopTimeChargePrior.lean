import LoopTimeChargeSample
/-!
# Reassembling the original lattice with an independent auxiliary frame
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

variable (e : (N 2).val = n+1)

lemma reblock {B : Ribbon N n × Line N → ℂ} (c : Continuous B) :
    (∫ x, ∫ a, ∫ v, B ((x,v),a) ∂(iid (upright N) (n+1)) ∂(upright N) ∂(iid (sides N) (n+1))) =
    ∫ b, B ((source e b,stream e b),b.2) ∂(lawSample N) := by
  have z : Continuous (fun r : Ribbon N n => ∫ a, B (r,a) ∂upright N) :=
    Bridge.cont _ (F:=fun r a => B (r,a)) c
  have y : Continuous (fun b : Sample N => B ((source e b,stream e b),b.2)) :=
    c.comp (((source_cont e).prodMk (stream_cont e)).prodMk continuous_snd)
  conv_rhs =>
    rw [integral_prod _ (y.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have q : MeasurePreserving (grouping e) (prior N) (law N n) := split_law e
  have h := q.integral_comp' (fun r => ∫ a, B (r,a) ∂upright N)
  rw [integral_prod _ (z.integrable_of_hasCompactSupport (.of_compactSpace _))] at h
  refine Eq.trans ?_ h.symm
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  exact integral_integral_swap
    ((c.comp (f:=fun s : Line N × Rows (Line N) n => ((x,s.2),s.1))
      (by fun_prop)).integrable_of_hasCompactSupport (.of_compactSpace _))

end Charge

#print axioms Charge.reblock

end YMCS.Torus.WilsonLoop.Time
