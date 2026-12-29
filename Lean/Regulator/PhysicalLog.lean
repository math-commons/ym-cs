import BallExpectation

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)
variable {P : Parameters} {C : ℝ}
variable (μ : Measure Colour.Triple) [μ.IsAddHaarMeasure]
    {τ : ℝ} {V : Field M} {U : Field (fine l M)}
    (W : Form (bare l M τ energy V U)) {β : ℝ} {k : ℤ}

open YMCS.Conditioned
open YMCS.RootSplit
variable [LinearOrder (Free l M)]


structure LocalLog {ι : Type} [LinearOrder ι] [Fintype ι] (I : Finset ι → ℂ) (b : ℝ)
    (c : ι → Finset ι → ℂ) : Prop where
  masks : YMCS.RootSplit.Data I c
  charge : ∀ x, ‖part c x‖ ≤ b
  step : ∀ A x, x ∈ A → ‖YMCS.RootSplit.delta I x A‖ ≤ b
  exact_value : Complex.exp (∑ x, part c x) = I univ

lemma triple_dim : Module.finrank ℝ Colour.Triple = 3 := by simp [Colour.Triple,Axis]

def assigned (P : Parameters) := YMCS.Masked.parts (vertices s G) P μ (fun _ => 1)

theorem fixed_log (b : Represents s W β k (allowed s) G)
    (a : Tuning s (dataPrice s τ k (allowed s)) P) (t : OutputUnits β l P.t) :
    LocalLog (expectation μ W β k P.t P.δ) ((P.t/P.u)^2) (assigned s G μ P) := by
  have r := vertex_row s G b.bound a
  have d := triple_dim
  have h : ∀ _ : Label l M, ‖(1:ℂ)‖ ≤ 1 := fun _ => norm_one.le
  have e : expectation μ W β k P.t P.δ =
      (fun A => YMCS.Occurrence.actual (vertices s G) P μ A (fun _ => 1)) :=
    funext fun A => (exact_mask s G μ W b a t A).symm
  rw [e]
  refine ⟨YMCS.Masked.data _ _ μ d r a.slack _ h,
    YMCS.Masked.size _ _ μ d r a.slack _ h,?_,
    YMCS.Masked.reconstruct _ _ μ d r a.slack _ h⟩
  intro A x hx
  obtain ⟨p,v,f⟩ := YMCS.Occurrence.coefficients _ P μ d r a.slack hx
  unfold YMCS.RootSplit.delta
  rw [← (f (fun _ => 1) h).2.2.tsum_eq]
  refine le_trans (tsum_of_norm_bounded p.hasSum ?_) v
  intro n
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) ((YMCS.Occurrence.character _ h).le n)


end
end YMCS.Torus.Vacuum.Slice
