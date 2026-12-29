import PackVanish
/-!
# Interpolate fixed positive separations by repeated reflection
-/
set_option autoImplicit false
noncomputable section
open Filter Real Finset
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Packing
variable {α : Type} {U : Filter α} {P C K : ℝ} {D : α → ℝ} {H Y : ℕ → α → ℝ}

def Folds (U : Filter α) (H : ℕ → α → ℝ) :=
  ∀ i, ∃ A : ℝ, ∀ᶠ x in U, H (i+1) x ^ 2 ≤ A * H i x

def Decays (U : Filter α) (H : ℕ → α → ℝ) :=
  ∀ i, Tendsto (H i) U (𝓝 0)

def Controlled (U : Filter α) (H D : α → ℝ) :=
  ∃ A : ℝ, ∀ᶠ x in U, ‖D x‖ ≤ A * H x

lemma of_square {f : α → ℝ} (q : ∀ᶠ x in U, f x ^ 2 ≤ D x)
    (h : Tendsto D U (𝓝 0)) : Tendsto f U (𝓝 0) := by
  have t := h.sqrt
  rw [Real.sqrt_zero] at t
  refine squeeze_zero_norm' ?_ t
  filter_upwards [q] with x a
  rw [Real.norm_eq_abs,← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt a

theorem Folds.all (a : Folds U H) (t : Tendsto (H 0) U (𝓝 0)) :
    Decays U H := by
  intro i
  induction i with
  | zero => exact t
  | succ i ih =>
    obtain ⟨A,q⟩ := a i
    exact of_square q (by simpa using ih.const_mul A)

theorem Controlled.small {f : α → ℝ} (b : Controlled U f D) (a : Tendsto f U (𝓝 0)) :
    Tendsto D U (𝓝 0) := by
  obtain ⟨A,q⟩ := b
  exact squeeze_zero_norm' q (by simpa using a.const_mul A)

theorem Decays.padded (t : Decays U H) (h : ∀ i, Controlled U (H i) (Y i)) :
    Decays U Y := fun i => (h i).small (t i)

#print axioms of_square
#print axioms Folds.all
#print axioms Controlled.small
#print axioms Decays.padded
end YMCS.Marked.FiniteLevel.Packing
