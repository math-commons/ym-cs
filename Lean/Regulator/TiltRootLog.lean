import TiltSeries
set_option autoImplicit false
open Set Filter Metric
open scoped Topology Classical
noncomputable section
namespace YMCS.SignedCover
namespace TiltDisk
open Complex

open Vertices Gibbs MeasureTheory
variable {ι J E α : Type} [NormedAddCommGroup E] [MeasurableSpace E]
  {V : Input ι α E ℂ} {P : Parameters} {v : α → ℂ}
  {N b : ℝ} {A : Conditioning.Cover ι J N} {z w : ℂ}
variable [Fintype ι] [LinearOrder ι]
open Finset
open Occurrence
variable [Countable α] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
def logSum (V : Input ι α E ℂ) (P : Parameters) (v : ℂ → α → ℂ) (z : ℂ) :=
  ∑ x : ι, rooted μ V P v x z

lemma sum_diff (r : Room P) (t : Local V P v A b)
    (dim : Module.finrank ℝ E = 3) :
    DifferentiableOn ℂ (logSum μ (amplified V) r.more (spin V v)) (closedBall 0 4) := by
  apply DifferentiableOn.fun_sum
  intro x _
  exact (rooted_diff μ r t dim x).mono (closedBall_subset_ball (by norm_num))

theorem reading (r : Room P) (t : Local V P v A b)
    (dim : Module.finrank ℝ E = 3) (h : ‖z‖ ≤ 4) :
    ‖logSum μ (amplified V) r.more (spin V v) z‖ ≤ Fintype.card ι ∧
    exp (logSum μ (amplified V) r.more (spin V v) z) =
      actual (amplified V) r.more μ univ (spin V v z) := by
  have q := spinning r t (h.trans (by norm_num))
  have e (x : ι) : rooted μ (amplified V) r.more (spin V v) x z =
      RootSplit.part (Masked.parts (amplified V) r.more μ (spin V v z)) x :=
    (Masked.formula _ _ μ dim q.row r.slack _ q.unit x).tsum_eq
  simp only [logSum,e]
  refine ⟨(norm_sum_le ..).trans ?_,Masked.reconstruct _ _ μ dim q.row r.slack _ q.unit⟩
  have p : (r.more.t/r.more.u)^2 ≤ 1 := pow_le_one₀ (div_nonneg r.more.tp.le
    (r.more.tp.trans r.slack).le) ((div_le_one (r.more.tp.trans r.slack)).mpr r.slack.le)
  simpa using (sum_le_sum (s := univ) (fun x _ =>
    (Masked.size _ _ μ dim q.row r.slack _ q.unit x).trans p))

end TiltDisk
end YMCS.SignedCover
end
