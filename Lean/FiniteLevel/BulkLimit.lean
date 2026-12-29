import BulkError
/-!
# Existence of a common free pressure with an exponential approximation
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

def modelBox (n : ℕ) : Shape := fun _ => ⟨4*n+1,by omega⟩
def reading (n : ℕ) := datum (modelBox n)

lemma modelOK {n r : ℕ} (h : n ≤ r) : spanOK (modelBox r) (4*n) := by
  intro i
  change 4*n < 4*r + 1
  omega

lemma free_cauchy : CauchySeq reading := by
  apply cauchySeq_of_le_tendsto_0 (fun n => 50 * (49/50:ℝ)^(n+1))
  · exact fun _ _ _ h k => compare (modelOK h) (modelOK k)
  · have h := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num) (by norm_num : (49:ℝ)/50 < 1)
    simpa only [pow_succ,zero_mul,mul_zero] using (h.mul_const (49/50)).const_mul 50

def perState := Classical.choose (cauchySeq_tendsto_of_complete free_cauchy)
def pressure : ℝ := 4 * perState

lemma convergence : Tendsto reading atTop (𝓝 perState) :=
  Classical.choose_spec (cauchySeq_tendsto_of_complete free_cauchy)

lemma finite_bound {n : ℕ} (h : spanOK N (4*n)) :
    dist (datum N) perState ≤ 50 * (49/50:ℝ)^(n+1) := by
  apply le_of_tendsto (tendsto_const_nhds.dist convergence)
  filter_upwards [eventually_ge_atTop n] with j t
  exact compare h (modelOK t)

lemma depth {m : ℝ} (h : ∀ i, m ≤ ((N i).val:ℝ)) :
    ∃ n : ℕ, spanOK N (4*n) ∧ m ≤ 4 * ((n:ℝ)+1) := by
  by_cases p : 0 < m
  · have a : 0 < ⌈m/4⌉₊ := Nat.ceil_pos.mpr (by linarith)
    obtain ⟨n,e⟩ := Nat.exists_eq_succ_of_ne_zero a.ne'
    have b : (n:ℝ) < m/4 := Nat.lt_ceil.mp (by omega)
    have c := Nat.le_ceil (m/4)
    rw [e,Nat.cast_succ] at c
    refine ⟨n,fun i => ?_,by linarith⟩
    have t : (4:ℝ) * n < (N i).val := by linarith [h i]
    exact_mod_cast t
  · exact ⟨0,fun i => (N i).pos,by push_cast; linarith⟩

end BulkFree

end LocalDet

#print axioms LocalDet.BulkFree.modelOK
#print axioms LocalDet.BulkFree.free_cauchy
#print axioms LocalDet.BulkFree.convergence
#print axioms LocalDet.BulkFree.finite_bound
#print axioms LocalDet.BulkFree.depth

end FiveBox
end YMCS.Marked.FiniteLevel
