import ShellScalars
/-!
# Quadratic differences at every grid and the full complex scalar discrepancy
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Shell

variable {d l x y α F H A B K L R ε : ℝ} {n i j : ℕ}


variable {a b : ℕ → ℂ} {E : ℕ → ℝ} {θ : ℝ}

abbrev weight (d l F : ℝ) := scaled l F (double d l F)

lemma weight_pos (d₀ : 0 < d) (e : 1 ≤ l) (p : 0 < F) (i : ℕ) :
    0 < weight d l F i := div_pos (double_pos d₀ e p i) (grid_pos e p i)

lemma weight_down (d₀ : 0 < d) (e : 1 ≤ l) (p : 0 < F) (j : ℕ) :
    weight d l F (j+1) ≤ weight d l F j := by
  have el : 0 < l := by linarith
  unfold weight scaled
  rw [grid_next]
  refine (div_le_div_of_nonneg_right (double_step d₀ e p j)
    (mul_pos el (grid_pos e p j)).le).trans_eq ?_
  exact mul_div_mul_left _ _ el.ne'

lemma compare_fields (d₀ : 0 < d) (e : 1 ≤ l) (p : 0 < F)
    (t : 0 ≤ θ) (k : 0 ≤ K) (u : A + θ*K ≤ K)
    (start : E n = 0)
    (step : ∀ j, j < n → E j ≤ A*weight d l F j + θ * E (j+1))
    (i : ℕ) (hi : i ≤ n) : E i ≤ K*weight d l F i := by
  induction hi using Nat.decreasingInduction with
  | self =>
    rw [start]
    exact mul_nonneg k (weight_pos d₀ e p _).le
  | of_succ j h ih =>
    have w := mul_le_mul_of_nonneg_left (ih.trans
      (mul_le_mul_of_nonneg_left (weight_down d₀ e p j) k)) t
    linarith only [w,step j h,mul_le_mul_of_nonneg_right u (weight_pos d₀ e p j).le]

structure Comparison (d l F A B θ : ℝ) (n : ℕ) (E : ℕ → ℝ) (a b : ℕ → ℂ) : Prop where
  start : E n = 0
  step : ∀ j, j < n → E j ≤ A*weight d l F j + θ * E (j+1)
  scalar : ∀ j, j < n → ‖a j - b j‖ ≤ A*weight d l F j + B*E (j+1)

def comparisonCost (A B θ : ℝ) := 2*(A + B*(A/(1-θ)))

lemma comp_nn (u : 0 ≤ A) (v : 0 ≤ B) (h : θ < 1) : 0 ≤ comparisonCost A B θ := by
  have : 0 < 1-θ := by linarith
  unfold comparisonCost
  positivity

theorem Comparison.total_error (q : Comparison d l F A B θ n E a b)
    (d₀ : 0 < d) (e : 2 ≤ l) (p : 0 < F)
    (u : 0 ≤ A) (v : 0 ≤ B) (t : 0 ≤ θ) (h : θ < 1) :
    ‖(∑ j ∈ range n, a j) - ∑ j ∈ range n, b j‖ ≤ comparisonCost A B θ/F := by
  have w : 0 < 1-θ := by linarith
  have g : 1 ≤ l := by linarith
  let K := A/(1-θ)
  have k : 0 ≤ K := div_nonneg u w.le
  have y : A + θ*K ≤ K := by
    have z : K * (1-θ) = A := div_mul_cancel₀ _ w.ne'
    linarith
  refine scaled_total d₀ e p (by positivity : 0 ≤ A+B*K) fun j hj => ?_
  have s := (compare_fields d₀ g p t k y q.start q.step (j+1) hj).trans
    (mul_le_mul_of_nonneg_left (weight_down d₀ g p j) k)
  change ‖a j-b j‖ ≤ (A+B*K)*weight d l F j
  linarith only [q.scalar j hj,mul_le_mul_of_nonneg_left s v]

#print axioms weight_pos
#print axioms weight_down
#print axioms compare_fields
#print axioms comp_nn
#print axioms Comparison.total_error

end YMCS.Marked.FiniteLevel.MixedUV.Shell
