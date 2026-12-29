import LoopMarkedReserve

/-!
# The common quantitative reserve guaranteed by an actual source
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)

def quota (s : Scale l m H) := Real.exp 16 * max 1 ((scaleHigh s)^2)⁻¹

lemma quota_one : 1 ≤ quota s := by
  have a : 1 ≤ Real.exp 16 := Real.one_le_exp (by norm_num)
  exact one_le_mul_of_one_le_of_one_le a (le_max_left _ _)

lemma quota_gain : 1 / quota s ≤ (scaleHigh s)^2 / Real.exp 16 := by
  have z := positive_high s
  apply (div_le_div_iff₀ (zero_lt_one.trans_le quota_one) (Real.exp_pos _)).mpr
  have h : 1 ≤ (scaleHigh s)^2 * max 1 ((scaleHigh s)^2)⁻¹ := by
    exact (mul_inv_cancel₀ (show (scaleHigh s)^2 ≠ 0 by positivity)).symm.le.trans
      (mul_le_mul_of_nonneg_left (le_max_right _ _) (sq_nonneg _))
  rw [one_mul,quota,mul_left_comm]
  exact le_mul_of_one_le_right (Real.exp_pos _).le h

lemma root_one : 1 ≤ rootPrice s := by
  have g := s.disk.data.pos
  have r : Real.exp (-(s.r/2)/3) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have y : 1 ≤ (1+Real.exp (-(s.r/2)/3))/(1-Real.exp (-(s.r/2)/3)) := by
    rw [one_le_div (by linarith)]
    linarith [Real.exp_pos (-(s.r/2)/3)]
  rw [rootPrice,RootCount.price]
  apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ y)
  norm_num

lemma quota_fits {P : Parameters} {A : ℝ} (d : TwoFields.Coarse.Ready s A P) :
    quota s ≤ P.C := by
  have p := zero_le_one.trans (quota_one (s:=s))
  have e : quota s = weightLoss s := rfl
  refine le_trans ?_ d.price
  rw [supportPrice,← e]
  exact le_trans (le_mul_of_one_le_right p (le_max_left 1 A))
    (le_mul_of_one_le_left (mul_nonneg p (zero_le_one.trans (le_max_left _ _))) root_one)

theorem quota_rescale {κ : Type} [AddCommMonoid κ] (W : Weight κ) (F : AbsoluteSeries.A κ) :
    ∃ k : ℝ, 0 ≤ k ∧ k = 2*Real.exp 8*cost W F / quota s ∧
      Real.exp 8 * cost W (k⁻¹ • F) ≤ quota s/2 ∧ k • (k⁻¹ • F) = F := by
  have b := zero_lt_one.trans_le (quota_one (s:=s))
  by_cases h : F = 0
  · subst F
    exact ⟨0,le_rfl,by simp [zeroCost],by simp [zeroCost]; positivity,by simp⟩
  have a := (norm_pos_iff.mpr h).trans_le (boundNorm W F)
  have n : 0 < 2*Real.exp 8*cost W F / quota s := by positivity
  refine ⟨_,n.le,rfl,?_,smul_inv_smul₀ n.ne' F⟩
  rw [scaleCost,abs_of_pos (inv_pos.mpr n)]
  exact le_of_eq (by field_simp)

#print axioms quota_one
#print axioms quota_gain
#print axioms root_one
#print axioms quota_fits
#print axioms quota_rescale
end YMCS.Torus.WilsonLoop.Marked
