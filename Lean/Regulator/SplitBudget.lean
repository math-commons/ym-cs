import MaskDiameter

open Filter Finset Topology MeasureTheory
open scoped Classical
namespace YMCS.JointMasks
noncomputable section
open Vertices CountableRows Occurrence OccurrenceRange Masked RootSplit Activities
open AbsoluteSeries Evaluation SpatialCost RowSubstitution
variable {ι α E Y J : Type*} [Fintype ι] [LinearOrder ι] [DecidableEq α]
    [PseudoMetricSpace Y] [DecidableEq Y] [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] [Countable α] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P) (slack : P.t < P.u)
    (p : ι → Y) (q : J → Y) (γ : α → J →₀ ℕ)
    {L : α → Finset Y} {D : α → ℝ} {σ : ℝ} (hs : 0 ≤ σ)
    {v : α → ℂ}

section grouping
variable {I K U : Type*} [Fintype I] [DecidableEq I] [AddCommMonoid U]
    (f : K → I) (c : K → A U) (B : I → Weight U) (b : K → ℝ)

/-- Collect the coefficients in the external variables separately
for every high support. No count of those supports enters. -/
theorem split_budget (sc : Summable c) (sb : Summable b) (nn : ∀ j, 0 ≤ b j)
    (one : ∀ j, cost (B (f j)) (c j) ≤ b j) :
    ∑ i, cost (B i) (∑' j, if i = f j then c j else 0) ≤ ∑' j, b j := by
  let d (i : I) (j : K) := if i = f j then b j else 0
  have a (i) : Summable (d i) := by
    apply (sb.indicator {j | i = f j}).congr
    intro j
    simp [Set.indicator,d]
  have u (i : I) : cost (B i) (∑' j, if i = f j then c j else 0) ≤ ∑' j, d i j := by
    have e : Summable (fun j => if i = f j then c j else 0) := by
      apply (sc.indicator {j | i = f j}).congr
      intro j
      simp [Set.indicator]
    refine sumLimit _ e.hasSum (a i).hasSum (fun j => ?_) (fun j => ?_)
    · unfold d; split; exact nn j; exact le_rfl
    by_cases h : i = f j
    · simpa only [d,h,if_true] using one j
    simp [d,h,zeroCost]
  refine (sum_le_sum (fun i _ => u i)).trans_eq ?_
  have t := hasSum_sum (s := univ) (f := d) (fun i _ => (a i).hasSum)
  exact t.unique (by simpa [d] using sb.hasSum)

end grouping

end
end YMCS.JointMasks
