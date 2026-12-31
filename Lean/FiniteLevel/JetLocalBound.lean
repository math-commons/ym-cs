import JetLocalScale
/-!
# The even part of the full logarithm at small amplitude
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

variable [LinearOrder ι] {S : Finset ι} (h : pulse S X)
    (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P)
include h hv row

lemma total :
    Summable (fun a => ‖letter V P v X a‖) ∧
    (∑' a, ‖letter V P v X a‖) ≤ remainder P S 1 := by
  have b := fun F => sparse_sum V P v X h hv row 1 F (fun a _ => V.pos a)
  exact ⟨summable_of_sum_le (fun _ => norm_nonneg _) b,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) b⟩

theorem even_error (u : linearCoords V) {r : ℝ} (hr : |r| ≤ 1) :
    ‖bulk V P v (r • X) + bulk V P v ((-r) • X) - 2*(r:ℂ)^2 * quadratic V P v X‖ ≤
      2 * |r|^4 * remainder P S 1 := by
  obtain ⟨a,c⟩ := total V P v X h hv row
  have e : Summable (second V P v X) := by
    refine Summable.of_norm_bounded a ?_
    intro i
    rw [second]
    split
    · exact le_rfl
    simp
  have i := (total V P v _ (small_pulse X h hr) hv row).1.of_norm
  have j := (total V P v _ (small_pulse X h (by simpa using hr : |-r| ≤ 1)) hv row).1.of_norm
  change ‖(∑' b, letter V P v (r • X) b) + (∑' b, letter V P v ((-r) • X) b) -
    2*(r:ℂ)^2 * (∑' b, second V P v X b)‖ ≤ _
  rw [← i.tsum_add j,← tsum_mul_left,← (i.add j).tsum_sub (e.mul_left _)]
  refine (norm_tsum_le_tsum_norm ((i.add j).sub (e.mul_left _)).norm).trans ?_
  refine le_trans (Summable.tsum_le_tsum (point_error V P v X h u hr)
    ((i.add j).sub (e.mul_left _)).norm (a.mul_left _)) ?_
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left c (by positivity)

#print axioms even_error
end YMCS.Curvature.Jet.Sparse
end
