import LocalJetMatched
import Mathlib.Data.Finsupp.Interval

/-!
# Exact finite coefficient convolution in the completed occurrence algebra
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} (m : α →₀ ℕ) (w : α → ℝ)
abbrev Taylor (α : Type) := A (α →₀ ℕ)

def below (m : α →₀ ℕ) := Finset.Icc 0 m

lemma below_iff (n : α →₀ ℕ) : n ∈ below m ↔ n ≤ m := by
  simp [below]

lemma atom_part (n : α →₀ ℕ) (c : ℂ) (Y : Taylor α) :
    entry m (atom n c * Y) = if n ≤ m then c * entry (m-n) Y else 0 := by
  have p := (projection m).hasSum ((reconstruct Y).mul_left (atom n c))
  change HasSum (fun i => entry m (atom n c * atom i (entry i Y))) (entry m (atom n c * Y)) at p
  rw [← p.tsum_eq,tsum_eq_sum (s:={m-n}),sum_singleton,atom_mul,SpatialCost.readAtom]
  · by_cases h : n ≤ m
    · rw [if_pos h,if_pos (add_tsub_cancel_of_le h)]
    have e : n + (m-n) ≠ m := fun g => h (by rw [← g]; exact le_self_add)
    rw [if_neg h,if_neg e]
  intro i hi
  rw [atom_mul,SpatialCost.readAtom,if_neg]
  intro h
  apply hi
  rw [mem_singleton,← h,add_tsub_cancel_left]

lemma entry_product (X Y : Taylor α) :
    entry m (X*Y) = ∑ n ∈ below m, entry n X * entry (m-n) Y := by
  have h := (projection m).hasSum ((reconstruct X).mul_right Y)
  change HasSum (fun n => entry m (atom n (entry n X) * Y)) (entry m (X*Y)) at h
  rw [← h.tsum_eq,tsum_eq_sum (s:=below m)]
  · apply sum_congr rfl
    intro n hn
    rw [atom_part,if_pos ((below_iff _ _).mp hn)]
  intro n hn
  rw [atom_part,if_neg (mt (below_iff _ _).mpr hn)]

lemma entry_unit (m : α →₀ ℕ) : entry m (1 : Taylor α) = if 0 = m then 1 else 0 := by
  have e : (1 : Taylor α) = atom 0 1 := by
    rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one]
  rw [e,SpatialCost.readAtom]

#print axioms below_iff
#print axioms atom_part
#print axioms entry_product
#print axioms entry_unit
end YMCS.Torus.WilsonLoop.Marked.High
