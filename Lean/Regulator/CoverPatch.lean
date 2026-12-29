import Activities
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Geometry and iteration of the periodic comparison

A finite type of occurrences can distinguish equal copies of a monomial.
Index types may have coincident positions. Only the triangle inequality
and separation of distinct copies in a projection fiber are used.
-/

open YMCS.Activities Finset

namespace YMCS.CoverPatch

variable {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
  {S : κ → Finset ι} {J : Finset κ} {T : Finset ι}

/-- Once an occurrence is visited, all of its indices can serve as
starting sites for the remaining collection. -/
lemma enlarge {k : κ} (reach : Reached S J T) :
    Reached S (J.erase k) (T ∪ S k) := by
  intro B hb hB
  obtain ⟨ht,hk⟩ := union_subset_iff.mp hb
  have cl : Closed S J B := by
    intro l hl
    by_cases e : l = k
    · subst l
      exact fun _ _ _ => hk
    exact hB l (mem_erase.mpr ⟨e,hl⟩)
  exact (sites_mono S (erase_subset k J)).trans (reach B ht cl)

variable [PseudoMetricSpace ι] {D : κ → ℝ}

theorem path_bound (x : ι) {r : ℝ} (reach : Reached S J T)
    (nn : ∀ k ∈ J, 0 ≤ D k)
    (diam : ∀ k ∈ J, ∀ a ∈ S k, ∀ b ∈ S k, dist a b ≤ D k)
    (start : ∀ a ∈ T, dist a x ≤ r) :
    ∀ a ∈ sites S J, dist a x ≤ r + ∑ k ∈ J, D k := by
  induction J using Finset.strongInductionOn generalizing T r with
  | _ J ih =>
    by_cases active : ∃ k ∈ J, ∃ i ∈ S k, i ∈ T
    · obtain ⟨k,hk,i,hi,hit⟩ := active
      have a0 : 0 ≤ D k := nn k hk
      have localStep (a : ι) (ha : a ∈ S k) : dist a x ≤ r + D k := by
        linarith [dist_triangle a i x, diam k hk a ha i hi, start i hit]
      have seed (a : ι) (ha : a ∈ T ∪ S k) : dist a x ≤ r + D k := by
        rcases mem_union.mp ha with h | h
        · exact (start a h).trans (le_add_of_nonneg_right a0)
        exact localStep a h
      have nn' : ∀ j ∈ J.erase k, 0 ≤ D j := fun j hj => nn j (mem_erase.mp hj).2
      have next := ih _ (erase_ssubset hk) (enlarge reach) nn'
        (fun j hj => diam j (mem_erase.mp hj).2) seed
      intro a ha
      rw [← sum_erase_add _ _ hk]
      obtain ⟨j,hj,hs⟩ := mem_sites.mp ha
      by_cases he : j = k
      · subst j
        linarith [localStep a hs, sum_nonneg nn']
      · have hn := next a (term_sub S (mem_erase.mpr ⟨he,hj⟩) hs)
        linarith
    · have closed : Closed S J T := by
        intro k hk i hi ht
        exact (active ⟨k,hk,i,hi,ht⟩).elim
      intro a ha
      exact (start a (reach T Subset.rfl closed ha)).trans
        (le_add_of_nonneg_right (sum_nonneg nn))

theorem short (x : ι) {r : ℝ} (reach : Reached S J {x})
    (nn : ∀ k ∈ J, 0 ≤ D k)
    (diam : ∀ k ∈ J, ∀ a ∈ S k, ∀ b ∈ S k, dist a b ≤ D k)
    (small : ∑ k ∈ J, D k < r) :
    ∀ a ∈ sites S J, dist a x < r := by
  have seed : ∀ a ∈ ({x} : Finset ι), dist a x ≤ 0 := by simp
  intro a ha
  exact (path_bound x reach nn diam seed a ha).trans_lt (by simpa using small)

/-- Translate a single label so one slot is in the ball. For another
slot y, a preimage z of its projected position in the ball is forced
to be y itself. -/
theorem unique_copy {B Y : Type*} [PseudoMetricSpace Y]
    (p : Y → B) (o : Y) {r : ℝ}
    (separated : ∀ a b, p a = p b → a ≠ b → 4*r ≤ dist a b)
    {u y z : Y} (base : dist u o < r) (within : dist y u < r)
    (localLift : dist z o < r) (same : p y = p z) : y = z := by
  by_contra ne
  have h := separated y z same ne
  have hn := dist_nonneg (x := u) (y := o)
  linarith [dist_triangle y u z, dist_triangle u o z, dist_comm o z]

/-- Any nonnegative sum over terms costing at least r in diameter can
spend ν of its exponent without a loss depending on the number of terms. -/
theorem tail {α : Type*} (F : Finset α) {v d : α → ℝ} {μ ν r C : ℝ}
    (hn : ∀ i ∈ F, 0 ≤ v i) (hν : 0 ≤ ν)
    (far : ∀ i ∈ F, r ≤ d i)
    (strong : ∑ i ∈ F, v i * Real.exp ((μ+ν)*d i) ≤ C) :
    ∑ i ∈ F, v i * Real.exp (μ*d i) ≤ Real.exp (-(ν*r))*C := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left strong (Real.exp_pos _).le)
  rw [mul_sum]
  apply sum_le_sum
  intro i hi
  rw [mul_left_comm, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (hn i hi)
  exact Real.exp_le_exp.mpr (by nlinarith [far i hi])

/-- Uniform envelope for errors carried over along a finite history.
The available drop per step is expressed in terms of the actual
period profile, so this also includes exceptional initial dilations. -/
theorem iterate {C c : ℝ} {E N : ℕ → ℝ} {j : ℕ}
    (hC : 0 ≤ C) (start : E 0 ≤ C * Real.exp (-c * N 0))
    (step : ∀ i < j, E (i+1) ≤ C * (E i + Real.exp (-c * N (i+1))))
    (room : ∀ i < j, 2*C * Real.exp (-c * (N i - N (i+1))) ≤ 1) :
    E j ≤ 2*C * Real.exp (-c * N j) := by
  induction j with
  | zero =>
    exact start.trans (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)
  | succ j ih =>
    have hj := ih (fun i h => step i (by omega)) (fun i h => room i (by omega))
    have cmp := mul_le_mul_of_nonneg_right (room j (by omega))
      (Real.exp_pos (-c * N (j+1))).le
    rw [mul_assoc, ← Real.exp_add, one_mul, show -c*(N j - N (j+1)) +
      -c*N (j+1) = -c*N j by ring] at cmp
    refine (step j (by omega)).trans ?_
    have aux := mul_le_mul_of_nonneg_left (hj.trans cmp) hC
    linarith

/-- The same argument applies to an extra power of the inverse coupling.
The scale weight is allowed to increase from input to output. -/
theorem iterate_weighted {C c : ℝ} {E N w : ℕ → ℝ} {j : ℕ}
    (hC : 0 ≤ C) (nonnegative : ∀ i, 0 ≤ w i)
    (mono : ∀ i < j, w i ≤ w (i+1))
    (start : E 0 ≤ C * w 0 * Real.exp (-c * N 0))
    (step : ∀ i < j, E (i+1) ≤ C * (E i + w (i+1) * Real.exp (-c * N (i+1))))
    (room : ∀ i < j, 2*C * Real.exp (-c * (N i - N (i+1))) ≤ 1) :
    E j ≤ 2*C * w j * Real.exp (-c * N j) := by
  induction j with
  | zero =>
    refine start.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
    exact mul_le_mul_of_nonneg_right (by linarith) (nonnegative 0)
  | succ j ih =>
    have hj := ih (fun i h => mono i (by omega)) (fun i h => step i (by omega))
      (fun i h => room i (by omega))
    have cmp := mul_le_mul_of_nonneg_right (room j (by omega))
      (Real.exp_pos (-c * N (j+1))).le
    rw [mul_assoc, ← Real.exp_add, one_mul, show -c*(N j - N (j+1)) +
      -c*N (j+1) = -c*N j by ring] at cmp
    have cmp' := mul_le_mul_of_nonneg_left cmp (nonnegative j)
    rw [mul_left_comm, ← mul_assoc] at cmp'
    have hm := mul_le_mul_of_nonneg_right (mono j (by omega))
      (Real.exp_pos (-c * N (j+1))).le
    refine (step j (by omega)).trans ?_
    have aux := mul_le_mul_of_nonneg_left ((hj.trans cmp').trans hm) hC
    linarith

end YMCS.CoverPatch
