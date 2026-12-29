import BareInterior
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}

theorem charged_ratio (a : 0 < r) (g : Continuous F) (p : ∀ U, 0 ≤ F U) (b : 0 < F 1) :
    ∃ A : ℝ, ∀ B : ℝ, 0 ≤ B → ∀ f : Test M, Away f r →
    (∫ U, charged B F U * f.w U ∂prior M) / (∫ U, charged B F U ∂prior M) ≤
      exp (A-B*r/2) := by
  letI := Laws.prior_open M
  let z := ∫ U, F U ∂prior M
  let y := ∫ U, seeded r F U ∂prior M
  have u : 0 < z := integral_pos_of_integrable_nonneg_nonzero (x := 1) g
    (g.integrable_of_hasCompactSupport (.of_compactSpace _)) p b.ne'
  have d : 0 < y := seeded_pos a g p b
  refine ⟨log z-log y,fun B s f q => ?_⟩
  have low := charged_floor r g p s
  rw [div_le_iff₀ ((mul_pos (exp_pos _) d).trans_le low)]
  refine (charged_roof g p s q).trans (le_trans ?_ (mul_le_mul_of_nonneg_left low (exp_pos _).le))
  change exp _ * z ≤ _ * (_ * y)
  rw [← mul_assoc,← exp_add,show log z-log y-B*r/2+ -(B*(r/2)) =
    -(B*r)+(log z-log y) by ring,exp_add,exp_sub,exp_log u,exp_log d,mul_assoc,div_mul_cancel₀ _ d.ne']

/-- The bare torus and level are fixed. The threshold works on every higher coupling
and simultaneously for every event outside the specified energy neighborhood. -/
theorem bare_tail (M : Shape) (k : ℤ) (a : 0 < r) :
    ∃ B₀ : ℝ, ∀ B ≥ B₀, ∀ f : Test M, Away f r →
      f.rare (Laws.start M B k) (Laws.start M B k) (B*r/4) := by
  have h := (Laws.nonzero M 0 k).2.2
  have n : 0 < ‖determinant k (1 : Field M)‖^2 :=
    pos_of_mul_pos_right h (gauge_pos _ _).le
  obtain ⟨A,b⟩ := charged_ratio (M := M) a (continuous_const (y := (1:ℝ)))
    (fun _ => zero_le_one) zero_lt_one
  obtain ⟨C,c⟩ := charged_ratio a ((determinant_continuous k).norm.pow 2)
    (fun _ => sq_nonneg _) n
  refine ⟨max 0 (4*max A C/r),fun B hB f j => ?_⟩
  have s := le_trans (le_max_left _ _) hB
  have t := (div_le_iff₀ a).mp ((le_max_right _ _).trans hB)
  have x := b B s f j
  simp only [charged,mul_one] at x
  exact ⟨x.trans (exp_le_exp.mpr (by linarith only [t,le_max_left A C])),
    (c B s f j).trans (exp_le_exp.mpr (by linarith only [t,le_max_right A C]))⟩

end
end YMCS.Torus.Vacuum.Forest
