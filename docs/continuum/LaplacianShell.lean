import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
/-!
# Finite-range pieces of the inverse square of the normalized lattice Laplacian

Use x = λ/12 in [0,1]. The jth multiplier has propagation radius at most
16 * 2^j. The argument uses real polynomials and requires no extension
of the finite-grid symbol through the origin.
-/
set_option autoImplicit false
noncomputable section
open Polynomial Finset Filter
open scoped Topology
namespace YMCS.CloverTail.Shell

def a : ℕ → ℝ[X]
  | 0 => 1
  | j+1 => a j * (1 - C ((4:ℝ)^j) * X * a j)

def b : ℕ → ℝ[X]
  | 0 => 0
  | j+1 => b j + C ((4:ℝ)^j) * a j ^ 2

def cutoff (j : ℕ) := b j * (1 + a j) * (1 + a j^2)
def piece (j : ℕ) := cutoff (j+1)^2 - cutoff j^2

theorem degrees (j : ℕ) :
    (a j).natDegree + 1 ≤ 2^j ∧ (b j).natDegree ≤ 2^j := by
  induction j with
  | zero => simp [a,b]
  | succ j ih =>
    have d := natDegree_mul_le (p:=C ((4:ℝ)^j)) (q:=X)
    have e := natDegree_mul_le (p:=C ((4:ℝ)^j) * X) (q:=a j)
    have f := natDegree_sub_le 1 (C ((4:ℝ)^j) * X * a j)
    have k := natDegree_mul_le (p:=a j) (q:=1 - C ((4:ℝ)^j) * X * a j)
    have u := natDegree_pow_le (p:=a j) (n:=2)
    have v := natDegree_mul_le (p:=C ((4:ℝ)^j)) (q:=a j^2)
    have z := natDegree_add_le (b j) (C ((4:ℝ)^j) * a j^2)
    rw [a,b,pow_succ]
    simp only [natDegree_C,natDegree_X,natDegree_one] at d e f v
    omega

lemma cutoff_degree (j : ℕ) : (cutoff j).natDegree ≤ 4 * 2^j := by
  have d := degrees j
  have e := natDegree_add_le 1 (a j)
  have f := natDegree_add_le 1 (a j^2)
  have u := natDegree_pow_le (p:=a j) (n:=2)
  have v := natDegree_mul_le (p:=b j) (q:=1 + a j)
  have w := natDegree_mul_le (p:=b j * (1 + a j)) (q:=1 + a j^2)
  simp only [natDegree_one] at e f
  unfold cutoff
  omega

theorem finite_range (j : ℕ) : (piece j).natDegree ≤ 16 * 2^j := by
  apply (natDegree_sub_le _ _).trans
  have x := natDegree_pow_le_of_le 2 (cutoff_degree (j+1))
  have y := natDegree_pow_le_of_le 2 (cutoff_degree j)
  rw [pow_succ (2:ℕ) j] at x
  omega

variable {x : ℝ}

lemma identity (j : ℕ) : x * (b j).eval x = 1 - (a j).eval x := by
  induction j with
  | zero => simp [a,b]
  | succ j ih =>
    simp only [a,b,eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_X,eval_one]
    rw [mul_add,ih]
    ring

theorem cutoff_eq (j : ℕ) : x * (cutoff j).eval x = 1 - ((a j).eval x)^4 := by
  simp only [cutoff,eval_mul,eval_add,eval_one,eval_pow,← mul_assoc,identity]
  ring

lemma control (h : 0 ≤ x) (k : x ≤ 1) (j : ℕ) :
    0 ≤ (a j).eval x ∧ (a j).eval x ≤ 1 ∧ 4^j * x * (a j).eval x ≤ 1 := by
  induction j with
  | zero => simpa [a] using k
  | succ j ih =>
    simp only [a,eval_mul,eval_sub,eval_X,eval_C,eval_one]
    let y := (4:ℝ)^j * x * (a j).eval x
    have p : 0 ≤ y := mul_nonneg (by positivity) ih.1
    have q : y ≤ 1 := ih.2.2
    refine ⟨mul_nonneg ih.1 (sub_nonneg.mpr q),?_,?_⟩
    · exact (mul_le_of_le_one_right ih.1 (sub_le_self 1 p)).trans ih.2.1
    · rw [pow_succ,show 4^j * 4 * x * ((a j).eval x * (1 - y)) = 4*y*(1-y) by
        unfold y; ring]
      nlinarith [sq_nonneg (2*y-1)]

#print axioms finite_range
#print axioms cutoff_eq
#print axioms control

theorem bounds (h : 0 ≤ x) (k : x ≤ 1) (j : ℕ) :
    let w := x^2 * (piece j).eval x
    0 ≤ w ∧ w ≤ 1 ∧ (4^j * x)^4 * w ≤ 2 := by
  have s := control h k j
  have t := control h k (j+1)
  have d : (a (j+1)).eval x ≤ (a j).eval x := by
    simp only [a,eval_mul,eval_sub,eval_X,eval_C,eval_one]
    exact mul_le_of_le_one_right s.1 (sub_le_self 1 (mul_nonneg (by positivity) s.1))
  have q := pow_le_pow_left₀ t.1 d 4
  have r := pow_le_one₀ s.1 s.2.1 (n:=4)
  dsimp only
  rw [piece,eval_sub,eval_pow,eval_pow,mul_sub,← mul_pow,← mul_pow,cutoff_eq,cutoff_eq]
  have p := pow_le_one₀ (mul_nonneg (by positivity) s.1) s.2.2 (n:=4)
  rw [mul_pow] at p
  have a₀ : 0 ≤ ((a (j+1)).eval x)^4 := by positivity
  have u := pow_le_pow_left₀ (sub_nonneg.mpr r) (sub_le_sub_left q (1:ℝ)) 2
  have v := pow_le_one₀ (sub_nonneg.mpr (q.trans r)) (sub_le_self 1 a₀) (n:=2)
  have w₀ : 0 ≤ (1 - (a j).eval x ^ 4)^2 := sq_nonneg _
  refine ⟨sub_nonneg.mpr u, by linarith only [v,w₀], ?_⟩
  have e : (1 - (a (j+1)).eval x ^ 4)^2 - (1 - (a j).eval x ^ 4)^2 ≤
      2 * (a j).eval x ^ 4 := by
    nlinarith only [v,sq_nonneg ((a j).eval x ^ 4)]
  exact (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ (4^j * x)^4)).trans
    (by linarith only [p])

theorem partial_sum (j : ℕ) :
    (∑ i ∈ range j, x^2 * (piece i).eval x) = (1 - (a j).eval x ^ 4)^2 := by
  simp only [piece,eval_sub,eval_pow,mul_sub,← mul_pow,cutoff_eq]
  rw [sum_range_sub (fun i => (1 - (a i).eval x ^ 4)^2)]
  simp [a]

theorem resolution (h : 0 < x) (k : x ≤ 1) :
    HasSum (fun j => x^2 * (piece j).eval x) 1 := by
  have v := tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 4⁻¹ by norm_num)
    (show (4:ℝ)⁻¹ < 1 by norm_num)
  have a₀ : Tendsto (fun j => (a j).eval x) atTop (𝓝 0) := by
    have v' := v.div_const x
    rw [zero_div] at v'
    refine squeeze_zero (fun j => (control h.le k j).1) (fun j => ?_) v'
    rw [inv_pow,le_div_iff₀ h,← one_div,le_div_iff₀ (by positivity)]
    linarith only [(control h.le k j).2.2]
  have c := (tendsto_const_nhds (x:=(1:ℝ)) |>.sub (a₀.pow 4)).pow 2
  rw [show (1 - (0:ℝ)^4)^2 = 1 by norm_num] at c
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun j => (bounds h.le k j).1) _).mpr
  simp_rw [partial_sum]
  exact c

#print axioms bounds
#print axioms partial_sum
#print axioms resolution

end YMCS.CloverTail.Shell
end
