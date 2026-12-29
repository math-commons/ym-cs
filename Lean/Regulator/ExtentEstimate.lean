import GroupCharge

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


omit [LinearOrder ι] [Fintype ι] in
lemma diam_pair (T : Finset ι) {a b : Y} (ha : a ∈ T.image p) (hb : b ∈ T.image p) :
    dist a b ≤ size p T := by
  rw [size,← coe_image]
  exact Metric.dist_le_diam_of_mem (finite_toSet _).isBounded ha hb

include dim row slack in
lemma extent_le (x : ι) (m : α →₀ ℕ) (h : coeff V P μ univ x m ≠ 0) :
    extent p x (sites V.S m.support) ≤ length (fun j => size p (V.S j)) m := by
  let L (j) := (V.S j).image p
  let D (j) := size p (V.S j)
  have inc (j) (i) (hi : i ∈ V.S j) : p i ∈ L j := mem_image_of_mem p hi
  have nn (j) : 0 ≤ D j := Metric.diam_nonneg
  have ds (j) (a) (ha : a ∈ L j) (b) (hb : b ∈ L j) : dist a b ≤ D j :=
    diam_pair p _ ha hb
  have sub (i) (hi : i ∈ insert x (sites V.S m.support)) :
      p i ∈ insert (p x) (sites L m.support) := by
    rcases mem_insert.mp hi with rfl|t
    · exact mem_insert_self _ _
    obtain ⟨j,hj,hk⟩ := mem_sites.mp t
    exact mem_insert_of_mem (term_sub L hj (inc j _ hk))
  apply Metric.diam_le_of_forall_dist_le
    (sum_nonneg fun j _ => mul_nonneg (Nat.cast_nonneg _) (nn j))
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  exact diameter V P μ dim row slack (mem_univ _) inc nn ds h (sub i hi) (sub j hj)

omit [LinearOrder ι] [Fintype ι] [Countable α] [DecidableEq α] in
lemma weighted {D : α → ℝ} (h : ∀ j, ‖v j‖ * Real.exp (σ * D j) ≤ 1)
    (m : α →₀ ℕ) : ‖power v m‖ * Real.exp (σ * length D m) ≤ 1 := by
  rw [power,Finsupp.prod,norm_prod,length,mul_sum,Real.exp_sum,← prod_mul_distrib]
  apply prod_le_one (fun _ _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  intro j _
  rw [norm_pow,mul_left_comm,Real.exp_nat_mul,← mul_pow]
  exact pow_le_one₀ (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le) (h j)

end
end YMCS.SpatialLog
