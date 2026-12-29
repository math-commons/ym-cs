import LoopStepBundleConjugate
/-!
# Running deficits and reference costs for arbitrary signed arc weights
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

variable {ι : Type*} {s : ι → ℝ} {c e : ℝ}

def Arc (s : ι → ℝ) (c e : ℝ) (L : List ι) : Prop :=
  (∀ X Y Z : List ι, L = X++Y++Z → -c ≤ (Y.map s).sum) ∧
  ∀ X Y : List ι, L = X++Y → -c ≤ e+(X.map s).sum

lemma Arc.floor {L : List ι} (w : Arc s c e L) : -c ≤ e := by
  simpa using w.2 [] L (by simp)

lemma Arc.next {i : ι} {L : List ι} (w : Arc s c e (i::L)) :
    Arc s c (min 0 (e+s i)) L := by
  constructor
  · intro X Y Z eq
    exact w.1 (i::X) Y Z (by simp [eq])
  · intro X Y eq
    have a := w.1 [i] X Y (by simp [eq])
    have b := w.2 (i::X) Y (by simp [eq])
    simp only [List.map_cons,List.sum_cons] at b
    rcases le_total 0 (e+s i) with v|v
    · rw [min_eq_left v,zero_add]
      exact a
    · rw [min_eq_right v]
      linarith

lemma split_gate (s e : ℝ) (D : Mat) :
    gate e * (D * gate s) =
      gate e * D * gate (-e) * gate (max 0 (e+s)) * gate (min 0 (e+s)) := by
  rw [Matrix.mul_assoc _ (gate (max 0 (e+s))),← gate_add,max_add_min,
    zero_add,Matrix.mul_assoc _ (gate (-e)),← gate_add,neg_add_cancel_left,Matrix.mul_assoc]

lemma split_price {D : Mat} (hc : c ≤ 1/4) (he : |e| ≤ c)
    (d : ‖D‖ ≤ 1) (s : ℝ) :
    ‖gate e * D * gate (-e) * gate (max 0 (e+s))‖ ≤ Real.exp (32*c*‖D-1‖) :=
  (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    (gate_small (le_max_left _ _))).trans (conjugate_bound hc he d))

end Bundle
end Step

#print axioms Step.Bundle.Arc.floor
#print axioms Step.Bundle.Arc.next
#print axioms Step.Bundle.split_gate
#print axioms Step.Bundle.split_price

end YMCS.Torus.WilsonLoop.Time
