import CutSpectrum
import FiniteWindow

/-!
# From a cut estimate to the normalized exterior coefficient
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical InnerProductSpace ComplexConjugate
namespace YMCS.Five.Exterior.Slab.Integrated
open Torus Torus.ShortTrace

open Matrix
open scoped ComplexOrder MatrixOrder
variable {ι : Type} [Fintype ι] {n r : ℕ} {p : ι → ℝ}
  {P F D : ι → Matrix (Fin n) (Fin n) ℂ}
  {A : Matrix (Fin n) (Fin n) ℂ} {c v ε : ℝ} {w : ℕ → ℝ}

lemma prob_elem {s : Finset ℕ} (j : ∀ i, 0 ≤ w i) (u : ∑ i ∈ s, w i ≤ 1)
    (r : ℕ) : (r.factorial:ℝ)*elem w r s ≤ 1 := by
  induction r generalizing s with
  | zero => simp [elem]
  | succ r ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,mul_comm _ (r.factorial:ℝ),
        mul_assoc,← unroll,mul_sum]
    refine le_trans (sum_le_sum (s:=s) (g:=w) fun i _ => ?_) u
    rw [mul_left_comm]
    exact mul_le_of_le_one_right (j _) (ih ((sum_le_sum_of_subset_of_nonneg
      (erase_subset _ _) (fun k _ _ => j k)).trans u))

lemma prob_rest (j : ∀ i, 0 ≤ w i) (m : ℕ) (b : ∑ i ∈ range (r+m), w i ≤ 1) :
    (r.factorial:ℝ)*elem w (r+1) (range (r+m)) ≤ ∑ i ∈ range m, w (r+i) := by
  induction m with
  | zero => simp [elem_short w r (r+1) (by omega)]
  | succ m ih =>
    have l : ∑ i ∈ range (r+m), w i ≤ 1 :=
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (fun k _ _ => j k)).trans b
    rw [← Nat.add_assoc,range_add_one,elem_insert _ _ notMem_range_self,
      sum_range_succ,mul_add,mul_left_comm _ (w (r+m))]
    exact add_le_add (ih l) (mul_le_of_le_one_right (j _) (prob_elem j l r))

/-- The local rank budget need not recover individual eigenvalues. -/
theorem Cover.exterior (s : Cover p P F D c r) (o : Ordered p F w)
    (b : fluct p P ≤ v) (h : bill p P D c v ≤ r.factorial*ε) (j : 0 ≤ ε) :
    coefficient (Exterior.power w (range n)) (r+1) ≤ ε := by
  rw [finite_newton]
  rcases lt_or_ge n r with e|e
  · rw [elem_short _ _ _ (by omega)]
    exact j
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < r.factorial by positivity)
  have t := prob_rest (r:=r) o.nn (n-r) (by rw [Nat.add_sub_of_le e];exact o.unit.le)
  rw [Nat.add_sub_of_le e] at t
  exact t.trans ((s.tail o e b).trans h)

lemma prob_coeff (j : ∀ i, 0 ≤ w i) (b : ∑ i ∈ range n, w i ≤ 1) (m : ℕ) :
    |coefficient (Exterior.power w (range n)) m| ≤ 1 := by
  rw [finite_newton,abs_of_nonneg (elem_nn j _ _)]
  have h : (1:ℝ) ≤ m.factorial := by exact_mod_cast Nat.factorial_pos m
  exact (le_mul_of_one_le_left (elem_nn j m _) h).trans (prob_elem j b m)

/-- Error in the normalized moments can be budgeted on a finite panel. -/
theorem Cover.moments (s : Cover p P F D c r) (o : Ordered p F w)
    (b : fluct p P ≤ v) (h : bill p P D c v ≤ r.factorial*ε) (j : 0 ≤ ε)
    {Q : ℕ → ℝ} {K : ℝ}
    (t : ∀ i, 0 < i → i ≤ r+1 →
      |Q i| ≤ 1 ∧ |Q i - Exterior.power w (range n) i| ≤ K*i) :
    coefficient Q (r+1) ≤ ε + K*((r:ℝ)+1) := by
  have e := probability_newton r 1 one_pos (prob_coeff o.nn o.unit.le) t
  have a : |coefficient Q (r+1) - coefficient (Exterior.power w (range n)) (r+1)| ≤
      K*((r:ℝ)+1) := by
    rw [coefficient,coefficient,← sub_div,abs_div,abs_of_pos (by positivity : 0 < (r:ℝ)+1),
      div_le_iff₀ (by positivity)]
    simpa using e
  linarith only [(abs_le.mp a).2,s.exterior o b h j]

#print axioms prob_elem
#print axioms prob_rest
#print axioms Cover.exterior
#print axioms prob_coeff
#print axioms Cover.moments

end YMCS.Five.Exterior.Slab.Integrated
