import LoopMarkedNormLog

/-!
# A finite degree cutoff before estimating moments of the exponential
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

variable {α : Type} (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

def tally (u : α →₀ ℕ) := u.sum (fun _ n => n)

lemma tally_add (u v : α →₀ ℕ) : tally (u+v) = tally u + tally v :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma tally_nonzero {u : α →₀ ℕ} (h : u ≠ 0) : 1 ≤ tally u := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr h
  exact (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)).trans
    (single_le_sum (f:=fun i => u i) (fun _ _ => Nat.zero_le _) hi)

lemma tally_mono {u v : α →₀ ℕ} (h : u ≤ v) : tally u ≤ tally v :=
  (Nat.le_add_right (tally u) (tally (v-u))).trans_eq (by
    rw [← tally_add,add_tsub_cancel_of_le h])

lemma power_vanish (X : Taylor α) (z : entry 0 X = 0) (k : ℕ) :
    tally m < k → entry m (X^k) = 0 := by
  induction k generalizing m with
  | zero => exact fun h => False.elim (Nat.not_lt_zero _ h)
  | succ k ih =>
    intro h
    rw [pow_succ',entry_product]
    apply sum_eq_zero
    intro i hi
    by_cases a : i = 0
    · rw [a,z,zero_mul]
    have g := tally_nonzero a
    have e : tally i + tally (m-i) = tally m := by
      rw [← tally_add,add_tsub_cancel_of_le ((below_iff _ _).mp hi)]
    rw [ih _ (by omega),mul_zero]

def bterm (X : Taylor α) (k : ℕ) := ((k.factorial:ℝ)⁻¹) • X^k

lemma trunc_exp (X : Taylor α) (z : entry 0 X = 0) {n : ℕ} (h : tally m ≤ n) :
    entry m (NormedSpace.exp X - 1) =
      entry m (∑ i ∈ range n, bterm X (i+1)) := by
  have s : HasSum (bterm X) (NormedSpace.exp X) := by
    unfold bterm
    simpa only [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂:=ℝ) X)
  have a := (projection m).hasSum s
  have y : entry m (NormedSpace.exp X) = entry m (∑ i ∈ range (n+1), bterm X i) := by
    change projection m _ = projection m _
    rw [← a.tsum_eq,map_sum]
    apply tsum_eq_sum
    intro i hi
    have c := lt_of_le_of_lt h (Nat.lt_of_succ_le (le_of_not_gt (mt mem_range.mpr hi)))
    change entry m (bterm _ _) = _
    rw [bterm,AbsoluteSeries.scale,power_vanish m X z _ c,smul_zero]
  rw [sum_range_succ',show bterm X 0 = 1 by simp [bterm]] at y
  change projection m _ = projection m _
  rw [map_sub]
  change projection m _ = _ at y
  rw [y]
  change projection m (_ + _) - _ = _
  rw [map_add,add_sub_cancel_right]

#print axioms tally_nonzero
#print axioms tally_mono
#print axioms power_vanish
#print axioms trunc_exp
end YMCS.Torus.WilsonLoop.Marked.High
