import CenterCoordinates
/-! Sup-norm control of the joined coarse and fine coordinates, from
scalar control of the free fine coordinates. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
namespace YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
noncomputable section
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Cells Schur.Window Schur.Window.Density Assembly
namespace Mixed
variable {N : Shape} {β τ : ℝ} {F : Field N → ℝ} {C : Schur.Cov N}

open Metric
variable {l : ℕ+} {M : Shape} {A : Field (fine l M) → ℝ}
    {D : Schur.Cov (fine l M)} (B : Branch l M β τ A)
variable {p : ℕ} {ρ δ K : ℝ}
open YMCS.Stationary YMCS.HighForm.Series Germ
open Assembly.Moving

namespace Susceptibility
open YMCS.Stationary.Reduced

open Continuation
open YMCS.Pointwise
variable {b r U V X : ℝ} {d : Prop}
variable {R G : ℝ}

def rawChart (u : Vars M) := code l M (atStationary B u)

def scaledChart (b : ℝ) (u : Vars M) := (16:ℝ) • rescaleChart l M b (atStationary B u)

lemma chart_zero (b : ℝ) : scaledChart B b 0 = 0 := by
  simp [scaledChart,station_zero]

lemma single_axis (e : AngleSlot M) (a : 1 ≤ R) :
    Jets d unit (fun x : Vars M => x e) R := by
  let L : Vars M →L[ℝ] ℝ := ContinuousLinearMap.proj e
  have k (c : AngleSlot M) : YMCS.Pointwise.slope L (unit c) = fun _ => unit c e := by
    funext x
    rw [YMCS.Pointwise.slope,L.hasFDerivAt.fderiv]; rfl
  change Jets _ _ L _
  refine ⟨L.contDiff.contDiffAt,by simp; linarith,fun i => ?_,fun _ i j => ?_⟩
  · rw [k]
    exact (norm_le_pi_norm (unit i) e).trans (by simpa [unit,Pi.norm_single] using a)
  · rw [k]
    simp [YMCS.Pointwise.slope]
    linarith

variable (old : Solved τ (fine l M) β D A) (ht : 0 < τ)
include old ht

lemma raw_jets (h : ∀ i, Jets d unit (freeValue B i) R) (a : 1 ≤ R) :
    Jets d unit (rawChart B) R := by
  have g : ContDiffAt ℝ ω (atStationary B) 0 :=
    (assemble M).contDiff.contDiffAt.prodMk (regular_path B old ht)
  apply Jets.pi ((code l M).contDiff.contDiffAt.comp _ g) (zero_le_one.trans a)
  intro j
  cases j with
  | inl i => exact h i
  | inr e => exact single_axis e a

lemma scaled_jets (b : ℝ) (h : ∀ i, Jets d unit (freeValue B i) R) (a : 1 ≤ R) :
    Jets d unit (scaledChart B b) (‖(16:ℝ)*b⁻¹‖ * R) := by
  let L := ((16:ℝ)*b⁻¹) • ContinuousLinearMap.id ℝ (Letter l M → ℝ)
  have m (x : Letter l M → ℝ) : ‖L x‖ ≤ ‖16*b⁻¹‖ * ‖x‖ := (norm_smul (16*b⁻¹) x).le
  refine ((raw_jets B old ht h a).map L m (norm_nonneg _)).congr (Eventually.of_forall fun x => ?_)
  change (16:ℝ) • b⁻¹ • rawChart B x = (16*b⁻¹) • rawChart B x
  rw [smul_smul]

end Susceptibility

end Mixed
end
end YMCS.Torus.Vacuum.Slice.ScoreRows.Propagation.VacuumDensity
