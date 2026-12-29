import LoopMarkedSamples

/-!
# Exact product rule for high-order samples of the completed algebra
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} (d : (α →₀ ℕ) → ℕ)
    (v : YMCS.Evaluation.Value (α →₀ ℕ)) (n : ℕ)
    (add : ∀ i j, d (i+j) = d i + d j) (zero : d 0 = 0)
    (X Y : Taylor α)

include add
lemma sample_atom_pair (i j : α →₀ ℕ) (b c : ℂ) :
    sample d v n (atom i b * atom j c) =
      ∑ k ∈ range (n+1), sample d v k (atom i b) * sample d v (n-k) (atom j c) := by
  rw [atom_mul,sample_atom,add,v.prod]
  by_cases a : d i ≤ n
  · rw [sum_eq_single_of_mem (d i) (mem_range.mpr (by omega)),sample_atom,sample_atom,if_pos rfl]
    · by_cases h : d i + d j = n
      · rw [if_pos h,if_pos (show d j = n-d i by omega)]
        ring
      rw [if_neg h,if_neg (show d j ≠ n-d i by omega),mul_zero]
    intro k _ hk
    rw [sample_atom,if_neg hk.symm,zero_mul]
  rw [if_neg (show d i + d j ≠ n by omega),eq_comm]
  apply sum_eq_zero
  intro k hk
  have := mem_range.mp hk
  rw [sample_atom,if_neg (by omega),zero_mul]

lemma sample_left (i : α →₀ ℕ) (b : ℂ) :
    sample d v n (atom i b * Y) =
      ∑ k ∈ range (n+1), sample d v k (atom i b) * sample d v (n-k) Y := by
  have h := (sample d v n).hasSum ((reconstruct Y).mul_left (atom i b))
  have s := hasSum_sum (s:=range (n+1)) fun k _ =>
    ((sample d v (n-k)).hasSum (reconstruct Y)).mul_left (sample d v k (atom i b))
  exact h.unique (s.congr_fun fun j => sample_atom_pair d v n add i j b (entry j Y))

theorem sample_product :
    sample d v n (X * Y) =
      ∑ k ∈ range (n+1), sample d v k X * sample d v (n-k) Y := by
  have h := (sample d v n).hasSum ((reconstruct X).mul_right Y)
  have s := hasSum_sum (s:=range (n+1)) fun k _ =>
    ((sample d v k).hasSum (reconstruct X)).mul_right (sample d v (n-k) Y)
  exact h.unique (s.congr_fun fun i => sample_left d v n add Y i (entry i X))

#print axioms sample_atom_pair
#print axioms sample_left
#print axioms sample_product
end YMCS.Torus.WilsonLoop.Marked.High
