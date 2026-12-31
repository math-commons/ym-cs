import JetLocalPolar
import JetGaussian
/-!
# Unit box bounds for the full quadratic phase and marks

Use each row budget once per high coordinate. No sparsity of
the input is required at this step.
-/
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace YMCS.Curvature.Jet.Sparse
open Vertices CountableRows Torus Torus.Vacuum
variable {ι α : Type} [Fintype ι] [LinearOrder ι] (V : Input ι α Colour.Triple ℂ)
    (P : Parameters) (v : α → ℂ) (X : ι → Colour.Triple)

omit [LinearOrder ι] in
lemma unit_cost :
    remainder P (univ : Finset ι) 2 ≤ (Fintype.card ι:ℝ) := by
  have t := P.tp
  have b := P.rp
  have c : 0 < P.C := lt_of_lt_of_le one_pos P.hc
  have a : P.C * (P.t/P.r) ≤ 1 := by
    rw [← mul_div_assoc]
    exact (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left P.td c.le) b.le).trans
      (P.ball.trans (by norm_num))
  rw [remainder,card_univ,mul_assoc,sq,← mul_assoc P.C]
  exact mul_le_of_le_one_right (by positivity)
    (mul_le_one₀ a (by positivity) (ratio_le P))

theorem unit_sum (h : pulse univ X) (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P)
    (q : α → Prop) [DecidablePred q] (lo : ∀ a, q a → 2 ≤ V.p a) :
    ‖∑' a, if q a then letter V P v X a else 0‖ ≤ (Fintype.card ι:ℝ) := by
  let f := fun a => if q a then letter V P v X a else 0
  have b (F : Finset α) : (∑ a ∈ F, ‖f a‖) ≤ remainder P (univ : Finset ι) 2 := by
    simpa only [f,apply_ite norm,norm_zero,sum_filter] using
      sparse_sum V P v X h hv row 2 (F.filter q) (fun a u => lo a (mem_filter.mp u).2)
  have t := summable_of_sum_le (fun a => norm_nonneg (f a)) b
  exact (norm_tsum_le_tsum_norm t).trans
    ((Real.tsum_le_of_sum_le (fun a => norm_nonneg (f a)) b).trans (unit_cost P))

theorem quadratic_unit (h : pulse univ X) (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V P) :
    ‖quadratic V P v X‖ ≤ (Fintype.card ι:ℝ) :=
  unit_sum V P v X h hv row (fun a => V.p a = 2 ∧ V.d a = 2) fun _ t => t.1.ge

open Marked.Rows
theorem mark_unit {n : ℕ} (tag : α → Option (Fin n)) (s : Spare P) (i : Fin n)
    (h : pulse univ X) (hv : ∀ a, ‖v a‖ ≤ 1) (row : Row V (twice P s)) :
    ‖quadField V P tag v s i X‖ ≤ (Fintype.card ι:ℝ) := by
  let q := fun a => tag a = some i ∧ V.p a = 2
  refine le_trans (le_of_eq ?_) (unit_sum V (twice P s) v X h hv row q (fun _ t => t.2.ge))
  congr 1
  apply tsum_congr
  intro a
  by_cases b : tag a = some i
  · simp [TagMoment.item,quad,q,b,letter,ite_mul]
  simp [TagMoment.item,q,b]

#print axioms quadratic_unit
#print axioms mark_unit
end YMCS.Curvature.Jet.Sparse
end
