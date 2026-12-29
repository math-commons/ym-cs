import FirstIntegral
import LogPrice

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


section grouping
variable {J I : Type*} [Fintype I] [DecidableEq I] (f : J → I) (c : J → ℂ)
    (w : I → ℝ) (b : J → ℝ)

/-- Collect equal supports only after absolute summation. The
bound on unallocated terms survives without a count of supports. -/
theorem group_price (hb : Summable b) (hn : ∀ i, 0 ≤ w i)
    (h : ∀ j, ‖c j‖ * w (f j) ≤ b j) :
    ∑ i, ‖∑' j, if i = f j then c j else 0‖ * w i ≤ ∑' j, b j := by
  let d (i : I) (j : J) := if i = f j then b j else 0
  have a (i) : Summable (d i) := by
    apply (hb.indicator {j | i = f j}).congr
    intro j
    simp [Set.indicator,d]
  have u (i) : ‖∑' j, if i = f j then c j else 0‖ * w i ≤ ∑' j, d i j := by
    rw [mul_comm,← Real.norm_of_nonneg (hn i),← norm_smul,Complex.real_smul,← tsum_mul_left]
    apply tsum_of_norm_bounded (a i).hasSum
    intro j
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hn i),mul_comm]
    by_cases e : i = f j
    · simpa only [e,d,if_true] using h j
    · simp [d,e]
  refine (sum_le_sum (fun i _ => u i)).trans_eq ?_
  have t := hasSum_sum (s := univ) (f := d) (fun i _ => (a i).hasSum)
  exact t.unique (by simpa [d] using hb.hasSum)

end grouping

def extent (x : ι) (T : Finset ι) := Metric.diam (p '' (insert x T : Finset ι))

def size (p : ι → Y) (T : Finset ι) := Metric.diam (p '' (T : Set ι))

end
end YMCS.SpatialLog
