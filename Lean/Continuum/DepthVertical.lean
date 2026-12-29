import DepthMoved
import DepthMovingBlock
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
variable {G : Shape}
open VacuumDensity VacuumDensity.Mixed VacuumDensity.Mixed.Susceptibility YMCS.Variation
open YMCS.Variation.Depth YMCS.Stationary YMCS.Stationary.Reduced
variable {t : ℝ}

variable {r s : ℕ → Transition l τ M} {c : ℝ}

variable {β : ℝ} {V₀ : Field (fine l M) → ℝ}
    {u v : ℕ → Sample p M p.T} {z : Sample p M p.T}
    {a₁ : ∀ i, Complete (u i)} {a₂ : ∀ i, Complete (v i)}

def curvature (t : ℝ) (s : Transition l τ M) := normalOp (off t s)

lemma curvature_read (gate : Gate t) (ht : 0 < τ) (s : Transition l τ M)
    (d : ContDiffAt ℝ ω (off t s) 0) :
    ∀ᶠ u : Vars M in 𝓝 0, (curvature t s u).toLinearMap =
      Stationary.hessian (Slice.physical s.B) (coarseAt t u,0) := by
  obtain ⟨o,r,ha,_⟩ := data (Inputs.solved s.old.live)
  have f := regular_physical s.B r o ht ha
  have b : Tendsto (fun u : Vars M => (u,(0:Space2 l M))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have a : Tendsto (fun u => (coarseAt t u,(0:Space2 l M))) (𝓝 0) (𝓝 0) :=
    (coarse_small gate M).prodMk_nhds tendsto_const_nhds
  filter_upwards [b.eventually (d.eventually (by simp)),a.eventually (f.eventually (by simp)),
    second_germ gate s] with u q k e
  apply LinearMap.ext
  intro x
  have h (y : Space2 l M) : inner ℝ (curvature t s u x) y =
      inner ℝ (Stationary.hessian (Slice.physical s.B) (coarseAt t u,0) x) y := by
    rw [curvature,normal_pair _ q,← e,Stationary.pairing,← Stationary.vertical k]
    rfl
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left]
  exact sub_eq_zero.mpr (h _)

lemma op_read (gate : Gate t) (ht : 0 < τ) (s : Transition l τ M)
    (d : ContDiffAt ℝ ω (off t s) 0) :
    ∀ᶠ u : Vars M in 𝓝 0, ∀ W : Form (leftAction s.B (coarseAt t u)),
      (curvature t s u).toLinearMap = W.op := by
  obtain ⟨o,r,ha,_⟩ := data (Inputs.solved s.old.live)
  have f := regular_physical s.B r o ht ha
  have a : Tendsto (fun u => (coarseAt t u,(0:Space2 l M))) (𝓝 0) (𝓝 0) :=
    (coarse_small gate M).prodMk_nhds tendsto_const_nhds
  filter_upwards [curvature_read gate ht s d,a.eventually (f.eventually (by simp)),
    (coarse_small gate M).eventually (Slice.critical s.B r o ht ha)] with u q b e W
  rw [q]
  apply LinearMap.ext
  exact YMCS.HighForm.conjugate (R := LinearIsometryEquiv.refl ℝ (Space2 l M))
    W.symm (Stationary.symmetric b) W.second (Stationary.second b e)
    (Eventually.of_forall fun _ => rfl)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
