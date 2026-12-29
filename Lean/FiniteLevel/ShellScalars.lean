import ShellFields
/-!
# Signed increments, terminal scalar bounds and controlled singleton subtractions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Shell

variable {d l x y α F H A B K L R ε : ℝ} {n i j : ℕ}


variable {a b : ℕ → ℂ}

lemma prefix_total (d₀ : 0 < d) (e : 2 ≤ l) (p : 0 < F)
    (k : 0 ≤ K) (h : ∀ j, j < n → ‖a j‖ ≤ K * double d l F j) :
    ‖∑ j ∈ range n, a j‖ ≤ 2*K := by
  have t := sum_le_sum (s:=range n) fun j hj => h j (mem_range.mp hj)
  rw [← mul_sum] at t
  refine ((norm_sum_le _ _).trans t).trans ?_
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left (total d₀.le p e n) k

lemma suffix_total (d₀ : 0 < d) (e : 2 ≤ l) (p : 0 < F)
    (k : 0 ≤ K) (h : ∀ j, j < n → ‖a j‖ ≤ K * double d l F j) (i : ℕ) :
    ‖∑ j ∈ Ico i n, a j‖ ≤ 2*K := by
  have t := sum_le_sum (s:=Ico i n) fun j hj => h j (mem_Ico.mp hj).2
  rw [← mul_sum] at t
  have g : ∑ j ∈ Ico i n, double d l F j ≤ ∑ j ∈ range n, double d l F j :=
    sum_le_sum_of_subset_of_nonneg (fun _ hj => mem_range.mpr (mem_Ico.mp hj).2)
      (fun j _ _ => (double_pos d₀ (by linarith : 1 ≤ l) p j).le)
  rw [mul_comm 2]
  exact ((norm_sum_le _ _).trans t).trans
    (mul_le_mul_of_nonneg_left (g.trans (total d₀.le p e n)) k)

lemma scaled_total (d₀ : 0 < d) (e : 2 ≤ l) (p : 0 < F)
    (k : 0 ≤ K) (h : ∀ j, j < n → ‖a j - b j‖ ≤ K * scaled l F (double d l F) j) :
    ‖(∑ j ∈ range n, a j) - ∑ j ∈ range n, b j‖ ≤ 2*K/F := by
  rw [← sum_sub_distrib,mul_div_assoc]
  refine prefix_total (a:=fun j => a j-b j) d₀ e p (div_nonneg k p.le) fun j hj => ?_
  refine (h j hj).trans ?_
  have g : 1 ≤ l := by linarith
  rw [scaled,← mul_div_assoc,div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_left (mul_nonneg k (double_pos d₀ g p j).le) p (floor p g j)

lemma single_sum (d₀ : 0 < d) (e : 2 ≤ l) (p : 0 < F) (i : ℕ) :
    ∑ j ∈ range i, single d l F (j+1) ≤ 2*single d l F i := by
  induction i with
  | zero =>
    simp only [sum_range_zero]
    exact mul_nonneg (by norm_num) (single_pos d₀ (by linarith : 1 ≤ l) p 0).le
  | succ i ih =>
    rw [sum_range_succ,single_step]
    have g : 2 ≤ l^3 := by
      have hh := widen (by linarith : 1 ≤ l) (by norm_num : (0:ℝ) ≤ 1) 2
      norm_num at hh
      exact e.trans hh
    linarith only [ih,mul_le_mul_of_nonneg_right g (single_pos d₀ (by linarith : 1 ≤ l) p i).le]

lemma residual (d₀ : 0 < d) (e : 2 ≤ l) (p : 0 < F)
    (k : 0 ≤ K) (h : ∀ j, j < i → ‖a j‖ ≤ K * single d l F (j+1)) :
    ‖∑ j ∈ range i, a j‖ ≤ 2*K*single d l F i := by
  have t := sum_le_sum (s:=range i) fun j hj => h j (mem_range.mp hj)
  rw [← mul_sum] at t
  refine ((norm_sum_le _ _).trans t).trans ?_
  exact (mul_le_mul_of_nonneg_left (single_sum d₀ e p i) k).trans_eq (by ring)

#print axioms prefix_total
#print axioms suffix_total
#print axioms scaled_total
#print axioms single_sum
#print axioms residual

end YMCS.Marked.FiniteLevel.MixedUV.Shell
