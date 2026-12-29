import LoopStepBundleArc
/-!
# Ordered matrix bound from one-sided inequalities on all consecutive arcs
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

namespace Step
open Reference Vacuum.Forest

namespace Bundle
open scoped Matrix.Norms.L2Operator
open Real

variable {ι : Type*} {s : ι → ℝ} {c e : ℝ} {D : ι → Mat}

def chain (s : ι → ℝ) (D : ι → Mat) (L : List ι) :=
  (L.map (fun i => D i * gate (s i))).prod

def mass (D : ι → Mat) (L : List ι) := (L.map (fun i => ‖D i-1‖)).sum

theorem Arc.estimate {L : List ι} (w : Arc s c e L)
    (hc : 0 ≤ c) (hc' : c ≤ 1/4) (he : e ≤ 0) (d : ∀ i, ‖D i‖ ≤ 1) :
    ‖gate e * chain s D L‖ ≤ Real.exp (4*c+32*c*mass D L) := by
  induction L generalizing e with
  | nil => simpa [chain,mass] using gate_bound hc w.floor
  | cons i L ih =>
    have hs : |e| ≤ c := by rw [abs_of_nonpos he]; linarith [w.floor]
    have r := split_price hc' hs (d i) (s i)
    have v := ih w.next (min_le_left ..)
    change ‖gate e * ((D i * gate (s i)) * chain s D L)‖ ≤ _
    rw [← Matrix.mul_assoc,split_gate, Matrix.mul_assoc _ (gate (min 0 (e + s i)))]
    refine (norm_mul_le ..).trans ((mul_le_mul r v (norm_nonneg _) (by positivity)).trans ?_)
    rw [← Real.exp_add]
    apply le_of_eq
    congr 1
    simp only [mass,List.map_cons,List.sum_cons]
    ring

theorem chain_bound {L : List ι} (w : Arc s c 0 L)
    (hc : 0 ≤ c) (hc' : c ≤ 1/4) (d : ∀ i, ‖D i‖ ≤ 1) :
    ‖chain s D L‖ ≤ Real.exp (4*c+32*c*mass D L) := by
  simpa [gate_zero] using w.estimate hc hc' le_rfl d

end Bundle
end Step

#print axioms Step.Bundle.Arc.estimate
#print axioms Step.Bundle.chain_bound

end YMCS.Torus.WilsonLoop.Time
