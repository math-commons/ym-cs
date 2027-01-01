import EntropyBinary

/-!
# A finite thermal rank from one normalized heat weight

The lower bound on the weight is fixed before choosing the aspect.
Both the heat list and the index may vary along the sequence.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology
namespace YMCS.Marked.Stress.Time
open Torus Torus.ShortTrace

variable {f : ℝ → ℝ} {X : ℕ → ℝ} {s c C : ℝ} {i : ℕ}

lemma share_squares (h : HeatList f X) (p : 0 < s) :
    HasSum (fun j => share f X s j ^ 2) (exp (-(2*f s - f (2*s)))) := by
  simpa only [rpow_two, mul_comm s (2:ℝ), mul_comm (f s) (2:ℝ), neg_sub] using
    (scale_list h p).2.2 2 two_pos

lemma defect_of_share (h : HeatList f X) (p : 0 < s)
    (hc : 0 < c) (hi : c ≤ share f X s i) :
    2*f s - f (2*s) ≤ -2*log c := by
  have q := (pow_le_pow_left₀ hc.le hi 2).trans
    (le_hasSum (share_squares h p) i (fun j _ => sq_nonneg _))
  have v := log_le_log (pow_pos hc 2) q
  rw [log_pow, log_exp, Nat.cast_ofNat] at v
  linarith only [v]

variable {P : Period → ℝ} {l : ℕ} {B u : ℕ → ℝ}

theorem scalar_of_defect (a : Regular P) (w : Replicas.Profile l P)
    (b : ∀ᶠ j in atTop, 0 < B j) (p : ∀ᶠ j in atTop, 0 < u j)
    (thin : Tendsto (fun j => u j / B j) atTop (𝓝 0))
    (cap : ∃ᶠ j in atTop, 2 * sectionLog P (B j) (u j) - sectionLog P (B j) (2*u j) ≤ C) :
    ∃ r : ℕ, 0 < r ∧ C < log ((r:ℝ)+1/2) ∧ ThermalBound.Scalar l r := by
  obtain ⟨r,h⟩ := exists_nat_gt (exp C)
  have hr : 0 < r := by exact_mod_cast (exp_pos _).trans h
  have margin : C < log ((r:ℝ)+1/2) :=
    (lt_log_iff_exp_lt (by linarith [exp_pos C])).mpr (by linarith)
  have test := exact_entropy hr (show (r:ℝ) < r+1/2 by linarith) (by linarith)
  have t : Tendsto (fun j => 2 * (u j / B j)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using thin.const_mul 2, ?_⟩
    filter_upwards [b,p] with j x y
    exact mul_pos two_pos (div_pos y x)
  obtain ⟨j,v,x,y,d⟩ := (cap.and_eventually (b.and (p.and (t.eventually test)))).exists
  refine ⟨r,hr,margin,(d l P a w).1.mp ⟨B j,x,?_⟩⟩
  change entropy (sectionLog P (B j)) (2 * (u j / B j) * B j) ≤ _
  rw [mul_assoc, div_mul_cancel₀ _ x.ne']
  obtain ⟨X,e⟩ := a.trace.lists (mul_pos two_pos x) (mul_pos two_pos x)
  have z := (entropy_bounds (section_convex a x) (mul_pos two_pos y)
    ((heat_smooth e).diff _ (mul_pos two_pos y))).2
  rw [effective, log_exp, mul_div_cancel_left₀ _ two_ne_zero] at z
  exact z.trans (v.trans margin.le)

theorem scalar_of_share (a : Regular P) (w : Replicas.Profile l P)
    (b : ∀ᶠ j in atTop, 0 < B j) (p : ∀ᶠ j in atTop, 0 < u j)
    (thin : Tendsto (fun j => u j / B j) atTop (𝓝 0)) (hc : 0 < c)
    (weight : ∃ᶠ j in atTop, ∃ (X : ℕ → ℝ) (i : ℕ),
      HeatList (sectionLog P (B j)) X ∧ c ≤ share (sectionLog P (B j)) X (u j) i) :
    ∃ r : ℕ, 0 < r ∧ -2*log c < log ((r:ℝ)+1/2) ∧ ThermalBound.Scalar l r := by
  refine scalar_of_defect a w b p thin ?_
  apply (weight.and_eventually p).mono
  rintro j ⟨⟨X,i,e,h⟩,y⟩
  exact defect_of_share e y hc h

#print axioms share_squares
#print axioms defect_of_share
#print axioms scalar_of_defect
#print axioms scalar_of_share

end YMCS.Marked.Stress.Time
