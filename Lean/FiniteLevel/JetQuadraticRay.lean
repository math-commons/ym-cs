import JetLocalScale
/-!
# Homogeneity on clipped rays

Only the two-coordinate product is rescaled. Neither cutoff nor law
depends on the perturbation parameter used to measure its coefficient.
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology Classical ComplexConjugate
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} (V : Input ι α Colour.Triple ℂ) (P : Parameters)
    (v : α → ℂ) (X : ι → Colour.Triple)

theorem homogeneous (u : linearCoords V) {Y : ι → Colour.Triple} {c : ℝ}
    (e : ∀ i, Input.clip P (Y i) = c • Input.clip P (X i)) :
    quadratic V P v Y = (c:ℂ)^2 * quadratic V P v X := by
  rw [quadratic,quadratic,← tsum_mul_left]
  refine tsum_congr fun a => ?_
  split
  · rename_i j
    unfold linearCoords at u
    simp only [letter,Input.term,e,u,prod_mul_distrib,prod_const,card_univ,
      Fintype.card_fin,j.2,Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_pow]
    ring
  rw [mul_zero]

lemma clip_in (h : ∀ i, ‖X i‖ ≤ P.δ/P.t) (i : ι) :
    Input.clip P (X i) = X i := if_pos (h i)

lemma unit_scaled (h : ∀ i, ‖X i‖ ≤ P.δ/P.t) [Fintype ι] :
    pulse univ ((P.t/P.δ) • X) := by
  have ep := P.tp
  have dp := P.tp.trans_le P.td
  refine ⟨?_,by simp⟩
  intro i
  rw [Pi.smul_apply,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (mul_le_mul_of_nonneg_left (h i) (by positivity : 0 ≤ P.t/P.δ)).trans_eq
    (by field_simp)

#print axioms homogeneous
end YMCS.Curvature.Jet.Sparse
end
