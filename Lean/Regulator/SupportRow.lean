import SupportRadius

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)


variable {C : ℝ} {G : RootIndex l M → HighSeries l M}

def supportPrice (s : Scale l m H) (C : ℝ) :=
  rootPrice s * (weightLoss s * max 1 C)

def major (s : Scale l m H) (G : RootIndex l M → HighSeries l M)
    (x : Free l M) (a : RootIndex l M × (Slot l M →₀ ℕ)) :=
  falloff s x a.1 * (weightLoss s * ((rawWeight s a.1).val a.2 * ‖entry a.2 (G a.1)‖))

lemma major_pos (x : Free l M) (a : RootIndex l M × (Slot l M →₀ ℕ)) :
    0 ≤ major s G x a :=
  mul_nonneg (Real.exp_pos _).le (mul_nonneg (weightLoss_pos s).le
    (mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _)))

lemma major_best (x : Free l M) (a : Label l M) (h : x ∈ supportAt a.val.2) :
    Real.exp (rateOut s * width a.val.2) * chargeAt s G a ≤ major s G x a.val := by
  have q : 0 ≤ chargeAt s G a :=
    mul_nonneg (Real.exp_pos _).le (mul_nonneg (norm_nonneg _) (pow_nonneg (highRadius_pos s).le _))
  refine (mul_le_mul (split_weight s a.val.1 a.val.2 h) (charge_bound s G a) q
    (mul_nonneg (Real.exp_pos _).le (SpatialCost.pos _ _))).trans_eq ?_
  rw [major]
  ring

lemma major_sum (b : Anchored s C G) (x : Free l M)
    (U : Finset (Slot l M →₀ ℕ)) :
    ∑ a ∈ univ ×ˢ U, major s G x a ≤ supportPrice s C := by
  rw [sum_product,supportPrice]
  have p := weightLoss_pos s
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (homes s x.val.1)
    (mul_nonneg p.le (le_max_of_le_left zero_le_one)))
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  simp only [major,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
  apply mul_le_mul_of_nonneg_left _ p.le
  exact ((SpatialCost.converges (rawWeight s i) (G i)).sum_le_tsum U
      (fun _ _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))).trans
    ((b.price i).trans (le_max_right _ _))

/-- Chapter 3 (2), without marks and with the real background held fixed. -/
theorem support_row (b : Anchored s C G) (F : Finset (Label l M)) (x : Free l M) :
    ∑ a ∈ F with x ∈ supportAt a.val.2,
      Real.exp (rateOut s * width a.val.2) * chargeAt s G a ≤ supportPrice s C := by
  let T := F.filter fun a => x ∈ supportAt a.val.2
  have j : T.image Subtype.val ⊆ univ ×ˢ (T.image fun a => a.val.2) := by
    intro a ha
    obtain ⟨b,hb,rfl⟩ := mem_image.mp ha
    exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hb⟩
  refine le_trans ?_ (major_sum s b x (T.image fun a => a.val.2))
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg j (fun a _ _ => major_pos s x a))
  rw [sum_image Subtype.val_injective.injOn]
  exact sum_le_sum fun a ha => major_best s x a (mem_filter.mp ha).2


end
end YMCS.Torus.Vacuum.Slice
