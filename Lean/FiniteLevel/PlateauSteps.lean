import PlateauRecover
/-!
# The observation grid for extending one spatial side
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
def step (x : ℝ) (k : ℕ) := (x-1)/(5*k)

lemma step_pos (j : 1 < x) (p : 0 < k) : 0 < step x k := by
  unfold step
  exact div_pos (sub_pos.mpr j) (by positivity)

lemma step_target (x : ℝ) (p : 0 < k) : 1+((5*k:ℕ):ℝ)*step x k = x := by
  unfold step
  push_cast
  field_simp
  ring

lemma step_range (l : 3 ≤ B) (v : B < x) (u : x ≤ 2*B) (p : 0 < k) :
    1+2*step x k ≤ B ∧
    (∀ j : ℕ, j ≤ 2*k → 1+j*step x k ∈ Set.Icc (1:ℝ) B) ∧
    (∀ j : ℕ, j ≤ 5*k → 1+j*step x k ∈ Set.Icc (1:ℝ) (2*B)) := by
  have a := step_pos (show 1 < x by linarith) p
  have m := step_target x p
  push_cast at m
  have g (j : ℕ) (w : j ≤ 2*k) : 1+j*step x k ∈ Set.Icc (1:ℝ) B := by
    have y : (j:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast w
    exact ⟨le_add_of_nonneg_right (by positivity),
      by linarith only [mul_le_mul_of_nonneg_right y a.le,m,l,u]⟩
  refine ⟨?_,g,?_⟩
  · simpa using (g 2 (by omega)).2
  intro j w
  have y : (j:ℝ) ≤ 5*(k:ℝ) := by exact_mod_cast w
  exact ⟨le_add_of_nonneg_right (by positivity),
    by linarith only [mul_le_mul_of_nonneg_right y a.le,m,u]⟩

lemma time_range (l : 3 ≤ B) (p : 0 < k) :
    1+2*(1/(k:ℝ)) ≤ B ∧
    ∀ j : ℕ, j ≤ 2*k → 1+j*(1/(k:ℝ)) ∈ Set.Icc (1:ℝ) B := by
  have g (j : ℕ) (w : j ≤ 2*k) : 1+j*(1/(k:ℝ)) ∈ Set.Icc (1:ℝ) B := by
    have y : (j:ℝ) ≤ 2*(k:ℝ) := by exact_mod_cast w
    have h : (j:ℝ)*(1/(k:ℝ)) ≤ 2 := by
      rw [← mul_div_assoc,mul_one,div_le_iff₀ (by positivity)]
      exact y
    exact ⟨le_add_of_nonneg_right (by positivity),by linarith⟩
  exact ⟨by simpa using (g 2 (by omega)).2,g⟩

#print axioms step_pos
#print axioms step_target
#print axioms step_range
#print axioms time_range
end YMCS.Marked.FiniteLevel.Plateau
