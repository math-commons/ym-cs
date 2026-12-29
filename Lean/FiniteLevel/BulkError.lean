import BulkLog
/-!
# Uniform quantitative Taylor remainder for the free log determinant per state
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open LatticePaths

namespace BulkFree

lemma one_error (j : State N) (n : ℕ) :
    |(∑ i ∈ range n, (evs N j)^(i+1) / ((i:ℝ)+1)) + Real.log (1 - evs N j)| ≤
      50 * (49/50:ℝ)^(n+1) := by
  have t := eig_bound j
  refine (Real.abs_log_sub_add_sum_range_le (t.trans_lt (by norm_num)) n).trans ?_
  rw [div_le_iff₀ (by linarith : 0 < 1 - |evs N j|)]
  exact (pow_le_pow_left₀ (abs_nonneg _) t (n+1)).trans (by
    rw [mul_comm 50,mul_assoc]
    exact le_mul_of_one_le_right (by positivity) (by linarith))

def datum (N : Shape) := freeLog N / size N
def estimate (N : Shape) (n : ℕ) := Real.log 5 - partialSum N n / 2

lemma estimate_error (N : Shape) (n : ℕ) :
    |datum N - estimate N n| ≤ 25 * (49/50:ℝ)^(n+1) := by
  have v := (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum (s:=univ) fun j => fun _ => one_error (N:=N) j n)
  rw [sum_add_distrib,← partial_formula,← log_det,sum_const,card_univ,nsmul_eq_mul] at v
  change |_ + _| ≤ size N * _ at v
  have s := size_positive N
  have z : size N * partialSum N n + 2 * (freeLog N - size N * Real.log 5) =
      2 * size N * (datum N - estimate N n) := by
    unfold datum estimate
    field_simp
    ring
  rw [z,abs_mul,abs_of_pos (by positivity : 0 < 2 * size N)] at v
  apply le_of_mul_le_mul_left _ (by positivity : 0 < 2 * size N)
  exact v.trans_eq (by ring)

lemma estimate_equal {M : Shape} {n : ℕ} (h : spanOK N (4*n)) (k : spanOK M (4*n)) :
    estimate N n = estimate M n := by
  unfold estimate partialSum
  congr 2
  apply sum_congr rfl
  intro i u
  have p := mem_range.mp u
  rw [(moment_degree (i+1)).trace (N:=N) (M:=M)
    (fun a => lt_of_le_of_lt (by omega) (h a)) (fun a => lt_of_le_of_lt (by omega) (k a))]

lemma compare {M : Shape} {n : ℕ} (h : spanOK N (4*n)) (k : spanOK M (4*n)) :
    dist (datum N) (datum M) ≤ 50 * (49/50:ℝ)^(n+1) := by
  refine (dist_triangle _ (estimate N n) _).trans ?_
  rw [dist_comm (estimate _ _) _,Real.dist_eq,Real.dist_eq]
  have v := estimate_error M n
  rw [← estimate_equal h k] at v
  linarith only [estimate_error N n,v]

end BulkFree

end LocalDet

#print axioms LocalDet.BulkFree.one_error
#print axioms LocalDet.BulkFree.estimate_error
#print axioms LocalDet.BulkFree.estimate_equal
#print axioms LocalDet.BulkFree.compare

end FiveBox
end YMCS.Marked.FiniteLevel
