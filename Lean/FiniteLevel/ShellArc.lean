import ShellMerge
/-!
# Stationary transport of a bounded source and its inverse-coupling correction
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Shell

variable {d l x y α F H A B K L R ε : ℝ} {n i j : ℕ}


variable {w b m : ℕ → ℝ}

def arc (l : ℝ) (i : ℕ) := (1/(4*l^2))^i

def transports (l : ℝ) (m : ℕ → ℝ) (n i : ℕ) :=
  ∑ j ∈ range (n-i), arc l j * m (i+j)

def grows (l : ℝ) (w : ℕ → ℝ) := ∀ i, w (i+1) ≤ l^2*w i

lemma powers (u : grows l w) (i j : ℕ) : w (i+j) ≤ (l^2)^j * w i := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine (u (i+j)).trans ?_
    rw [pow_succ' (l^2) j,mul_assoc]
    exact mul_le_mul_of_nonneg_left ih (sq_nonneg _)

lemma series (n : ℕ) : ∑ j ∈ range n, (1/4:ℝ)^j ≤ 2 := by
  linarith only [geom_sum_mul (1/4:ℝ) n, pow_nonneg (by norm_num : (0:ℝ) ≤ 1/4) n]

lemma arc_bound (u : grows l w) (e : 0 < l) (a : 0 ≤ K) (o : 0 ≤ w i)
    (v : ∀ j, j < n → m j ≤ K*w j) :
    transports l m n i ≤ 2*K*w i := by
  have x : transports l m n i ≤ ∑ j ∈ range (n-i), (1/4:ℝ)^j * (K * w i) := by
    refine sum_le_sum fun j hj => ?_
    have b := (v (i+j) (by have := mem_range.mp hj; omega)).trans
      (mul_le_mul_of_nonneg_left (powers u i j) a)
    refine (mul_le_mul_of_nonneg_left b (by unfold arc; positivity : 0 ≤ arc l j)).trans_eq ?_
    have y : arc l j * (l^2)^j = (1/4:ℝ)^j := by
      rw [arc,← mul_pow,show 1/(4*l^2)*(l^2) = 1/4 by field_simp]
    rw [← y]
    ring
  rw [← sum_mul] at x
  rw [mul_assoc]
  exact x.trans (mul_le_mul_of_nonneg_right (series _) (mul_nonneg a o))

def scaled (l F : ℝ) (w : ℕ → ℝ) (i : ℕ) := w i / grid l F i

lemma scale_growth (p : 0 < F) (e : 1 ≤ l) (u : ∀ j, w (j+1) ≤ l^3 * w j) :
    grows l (scaled l F w) := by
  have el : 0 < l := by linarith
  intro j
  have h := p.trans_le (floor p e j)
  rw [scaled,scaled,grid_next,← mul_div_assoc]
  field_simp
  linarith only [u j]

#print axioms powers
#print axioms series
#print axioms arc_bound
#print axioms scale_growth

end YMCS.Marked.FiniteLevel.MixedUV.Shell
