import FinitePatch
import CoverPatch

/-!
Spatial consequence of the countable occurrence expansion.
The extra positions in each entry include angles, marks and anchors.
They may enlarge the diameter without entering the independent support.
-/

namespace YMCS.OccurrenceRange
open Occurrence CountableRows Vertices Activities MeasureTheory Finset

noncomputable section
variable {ι α Y : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α]
    [DecidableEq Y] {S : α → Finset ι} {J : Finset α}
    {x : ι} {p : ι → Y} {L : α → Finset Y}

omit [DecidableEq α] in
theorem record (r : Reached S J {x}) (used : ∀ a ∈ J, (S a).Nonempty)
    (inc : ∀ a, ∀ i ∈ S a, p i ∈ L a) : Reached L J {p x} := by
  intro C cx cl
  let T := univ.filter fun i => p i ∈ C
  have tx : {x} ⊆ T := singleton_subset_iff.mpr
    (mem_filter.mpr ⟨mem_univ _,singleton_subset_iff.mp cx⟩)
  have closed : Closed S J T := by
    intro a ha i hi ht j hj
    exact mem_filter.mpr ⟨mem_univ _,cl a ha _ (inc a i hi)
      (mem_filter.mp ht).2 (inc a j hj)⟩
  intro y hy
  obtain ⟨a,ha,h⟩ := mem_sites.mp hy
  obtain ⟨i,hi⟩ := used a ha
  have t := r T tx closed (term_sub S ha hi)
  exact cl a ha _ (inc a i hi) (mem_filter.mp t).2 h

omit [DecidableEq α] in
theorem move {y z : Y} (r : Reached L J {y}) (hz : z ∈ sites L J) :
    Reached L J {z} := by
  intro C zc cl
  by_cases h : y ∈ C
  · exact r C (singleton_subset_iff.mpr h) cl
  let T := insert y (sites L J) \ C
  have closed : Closed L J T := by
    intro a ha i hi ht j hj
    refine mem_sdiff.mpr ⟨mem_insert_of_mem (term_sub L ha hj),?_⟩
    intro hc
    exact (mem_sdiff.mp ht).2 (cl a ha j hj hc hi)
  have seed : {y} ⊆ T :=
    singleton_subset_iff.mpr (mem_sdiff.mpr ⟨mem_insert_self _ _,h⟩)
  exact ((mem_sdiff.mp (r T seed closed hz)).2 (singleton_subset_iff.mp zc)).elim

variable [PseudoMetricSpace Y] {D : α → ℝ}

theorem pair {y a b : Y} (r : Reached L J {y})
    (nn : ∀ j, 0 ≤ D j)
    (diam : ∀ j, ∀ z ∈ L j, ∀ w ∈ L j, dist z w ≤ D j)
    (ha : a ∈ insert y (sites L J)) (hb : b ∈ insert y (sites L J)) :
    dist a b ≤ ∑ j ∈ J, D j := by
  have path {v w : Y} (rv : Reached L J {v}) (hw : w ∈ sites L J) :
      dist w v ≤ ∑ j ∈ J, D j := by
    have seed : ∀ e ∈ ({v} : Finset Y), dist e v ≤ 0 := by simp
    simpa using CoverPatch.path_bound v rv (fun j _ => nn j)
      (fun j _ => diam j) seed w hw
  rcases mem_insert.mp hb with rfl|h
  · rcases mem_insert.mp ha with rfl|ha
    · rw [dist_self]; exact sum_nonneg fun _ _ => nn _
    · exact path r ha
  rcases mem_insert.mp ha with rfl|ha
  · rw [dist_comm]; exact path r h
  exact path (move r h) ha

def length (D : α → ℝ) (m : α →₀ ℕ) :=
  ∑ a ∈ m.support, (m a : ℝ) * D a

omit [DecidableEq α] in
theorem count (nn : ∀ j, 0 ≤ D j) (m : α →₀ ℕ) :
    ∑ j ∈ m.support, D j ≤ length D m := by
  apply sum_le_sum
  intro j hj
  have h : 1 ≤ m j := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hj)
  exact le_mul_of_one_le_left (nn j) (by exact_mod_cast h)

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
  (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
  {B : Finset ι} (hx : x ∈ B)
  (inc : ∀ a, ∀ i ∈ V.S a, p i ∈ L a) (nn : ∀ j, 0 ≤ D j)
  (diam : ∀ j, ∀ z ∈ L j, ∀ w ∈ L j, dist z w ≤ D j)

include dim row slack hx inc nn diam in
theorem diameter {m : α →₀ ℕ} (nz : coeff V P μ B x m ≠ 0)
    {a b : Y} (ha : a ∈ insert (p x) (sites L m.support))
    (hb : b ∈ insert (p x) (sites L m.support)) :
    dist a b ≤ length D m := by
  have reach := FinitePatch.reached V P μ dim row slack hx nz
  have used : ∀ a ∈ m.support, (V.S a).Nonempty :=
    fun a _ => ⟨_,V.incl a ⟨0,V.count a⟩⟩
  exact (pair (record reach used inc) nn diam ha hb).trans (count nn m)

include dim row slack hx inc nn diam in
theorem tail {ν σ r : ℝ} (hν : 0 ≤ ν) (hσ : 0 ≤ σ)
    (f : (α →₀ ℕ) → ℝ) (pos : ∀ m, 0 ≤ f m) (le : ∀ m, f m ≤ 1)
    (d : (α →₀ ℕ) → ℝ)
    (measured : ∀ m, f m ≠ 0 → coeff V P μ B x m ≠ 0 →
      ∃ a ∈ insert (p x) (sites L m.support),
      ∃ b ∈ insert (p x) (sites L m.support), d m ≤ dist a b ∧ r ≤ dist a b) :
    let cost := fun m => f m * ‖coeff V P μ B x m‖ *
      Real.exp (σ*d m - (σ+ν)*length D m)
    Summable cost ∧ (∑' m, cost m) ≤ Real.exp (-(ν*r))*(P.t/P.u)^2 := by
  obtain ⟨s,t,_⟩ := coefficients V P μ dim row slack hx
  have bound (m : α →₀ ℕ) :
      f m * ‖coeff V P μ B x m‖ * Real.exp (σ*d m - (σ+ν)*length D m) ≤
        Real.exp (-(ν*r)) * ‖coeff V P μ B x m‖ := by
    by_cases e : f m = 0
    · rw [e,zero_mul,zero_mul]; positivity
    by_cases z : coeff V P μ B x m = 0
    · simp [z]
    obtain ⟨a,ha,b,hb,h,k⟩ := measured m e z
    have u := diameter V P μ dim row slack hx inc nn diam z ha hb
    rw [mul_comm (Real.exp _)]
    exact mul_le_mul (mul_le_of_le_one_left (norm_nonneg _) (le m))
      (Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_left (h.trans u) hσ,
        mul_le_mul_of_nonneg_left (k.trans u) hν])) (Real.exp_pos _).le (norm_nonneg _)
  have nonneg (m : α →₀ ℕ) :
      0 ≤ f m * ‖coeff V P μ B x m‖ * Real.exp (σ*d m - (σ+ν)*length D m) :=
    mul_nonneg (mul_nonneg (pos m) (norm_nonneg _)) (Real.exp_pos _).le
  have v := s.mul_left (Real.exp (-(ν*r)))
  have sm := Summable.of_nonneg_of_le nonneg bound v
  refine ⟨sm,(sm.tsum_le_tsum bound v).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left t (Real.exp_pos _).le

end
end YMCS.OccurrenceRange
