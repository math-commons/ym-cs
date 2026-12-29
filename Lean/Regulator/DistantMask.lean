import CutoffUniform

open Filter Finset Topology MeasureTheory
open scoped Classical
namespace YMCS.SpatialLog
noncomputable section
open Vertices CountableRows Occurrence OccurrenceRange Masked RootSplit Activities
variable {ι α E Y : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq α]
    [PseudoMetricSpace Y] [DecidableEq Y] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (p : ι → Y) {σ : ℝ} (hs : 0 ≤ σ)
    {v : α → ℂ}


omit [Fintype ι] [DecidableEq Y] in
lemma outside {x y : ι} {T : Finset ι} (h : y ∈ T) :
    dist (p x) (p y) ≤ extent p x T := by
  unfold extent
  apply Metric.dist_le_diam_of_mem ((finite_toSet _).image p).isBounded
  · exact ⟨x,mem_insert_self _ _,rfl⟩
  · exact ⟨y,mem_insert_of_mem h,rfl⟩

lemma zeta_full (c : Finset ι → ℂ) (A : Finset ι) :
    zeta c A = ∑ T, if T ⊆ A then c T else 0 := by
  rw [zeta,← sum_filter]
  congr 1
  ext
  simp

omit [DecidableEq Y] in
include hs in
theorem distant {x : ι} {I : Finset ι → ℂ} {g : ι → Finset ι → ℂ}
    (laws : Data I g) {b : ℝ}
    (size : ∑ T, ‖g x T‖ * Real.exp (σ * extent p x T) ≤ b)
    (A B : Finset ι) (R : ℝ)
    (same : ∀ y, dist (p x) (p y) < R → (y ∈ A ↔ y ∈ B)) :
    ‖delta I x A - delta I x B‖ ≤ Real.exp (-(σ*R)) * b := by
  have near (T : Finset ι) (e : extent p x T < R) : T ⊆ A ↔ T ⊆ B :=
    ⟨fun f i hi => (same i ((outside p hi).trans_lt e)).mp (f hi),
     fun f i hi => (same i ((outside p hi).trans_lt e)).mpr (f hi)⟩
  rw [← laws.localSum,← laws.localSum,zeta_full,zeta_full,← sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) (le_trans ?_ (mul_le_mul_of_nonneg_left size (Real.exp_pos _).le))
  rw [mul_sum]
  apply sum_le_sum
  intro T _
  by_cases h : extent p x T < R
  · simp only [near T h,sub_self,norm_zero]
    positivity
  have w : ‖g x T‖ ≤ Real.exp (-(σ*R)) * (‖g x T‖ * Real.exp (σ * extent p x T)) := by
    rw [mul_left_comm,← Real.exp_add]
    apply le_mul_of_one_le_right (norm_nonneg _)
    exact Real.one_le_exp (by linarith [mul_le_mul_of_nonneg_left (le_of_not_gt h) hs])
  split_ifs <;> simp only [sub_zero,sub_self,zero_sub,norm_neg,norm_zero] <;>
    first | exact w | exact (norm_nonneg _).trans w

end
end YMCS.SpatialLog
