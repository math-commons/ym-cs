import PackWick
/-!
# Single-scale shapes imply fixed-separation saturation without uniformity in shape
-/
set_option autoImplicit false
noncomputable section
open Filter Real Finset
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Packing
variable {α : Type} {U : Filter α} {P C K : ℝ} {D : α → ℝ} {H Y : ℕ → α → ℝ}

def Axial (U : Filter α) (D : α → ℝ) (R : ℕ → α → ℝ) :=
  ∀ m, ∀ᶠ x in U, 0 ≤ D x ∧ D x ≤ R m x - 1

theorem Axial.squeeze {R : ℕ → α → ℝ} {z : ℕ → ℝ}
    (h : Axial U D R) (l : Tendsto z atTop (𝓝 1))
    (q : ∀ m ε, (0:ℝ) < ε → ∀ᶠ x in U, R m x ≤ z m + ε) :
    Tendsto D U (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε p
  obtain ⟨m,a⟩ := (l.eventually (gt_mem_nhds (lt_add_of_pos_right (1:ℝ) (half_pos p)))).exists
  filter_upwards [h m,q m (ε/2) (half_pos p)] with x b c
  rw [Real.dist_eq,sub_zero,abs_of_nonneg b.1]
  linarith [b.2]

theorem Axial.limit {R : ℕ → α → ℝ} (h : Axial U D R)
    (w : ∀ m, Tendsto (R m) U (𝓝 (wick m))) :
    Tendsto D U (𝓝 0) := by
  apply h.squeeze wick_limit
  intro m ε p
  exact ((w m).eventually (gt_mem_nhds (lt_add_of_pos_right (wick m) p))).mono
    fun x t => t.le

lemma ratio_limit {d g f : α → ℝ} {u t : ℝ}
    (a : 0 < u)
    (q : Tendsto (fun x => d x ^ 6 * g x) U (𝓝 u))
    (b : Tendsto (fun x => d x ^ 12 * f x) U (𝓝 (u^2 * t))) :
    Tendsto (fun x => f x / g x ^ 2) U (𝓝 t) := by
  have h := b.div (q.pow 2) (pow_ne_zero _ a.ne')
  rw [mul_div_cancel_left₀ _ (pow_ne_zero _ a.ne')] at h
  refine h.congr' ?_
  filter_upwards [q.eventually (lt_mem_nhds a)] with x p
  have z : d x ^ 12 ≠ 0 := pow_ne_zero _ (by
    intro e
    change 0 < d x ^ 6 * g x at p
    simp [e] at p)
  dsimp
  rw [mul_pow,← pow_mul,show (6:ℕ)*2 = 12 by decide,mul_div_mul_left _ _ z]

#print axioms Axial.squeeze
#print axioms Axial.limit
#print axioms ratio_limit
end YMCS.Marked.FiniteLevel.Packing
