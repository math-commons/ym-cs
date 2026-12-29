import DepthSequences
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
variable {u v : ℕ → Sample p M D}

def Sample.pull (u : Sample p M D) := u.S.run u.x

lemma Sample.path (gate : Gate p.t) (z : Sample p M D) :
    ∃ s : Transition l τ M, s.old.n = z.n ∧
      readTotal z.pull =ᶠ[𝓝 0] readTotal z.x ∘ rawAngles p.t s :=
  z.physical.transport_germ gate z.pos z.fee

lemma pull_match (gate : Gate p.t) (ht : 0 < τ) (h : ∀ n, PathLimit l τ n)
    (a : Tendsto (fun i => (u i).n) atTop atTop)
    (b : Tendsto (fun i => (v i).n) atTop atTop)
    (w : sharedInputs u v) (d : 0 < ε) :
    ∀ᶠ i in atTop, MatchAt p ε (u i).pull (v i).pull := by
  choose r t e using fun i => (u i).path gate
  choose s t' f using fun i => (v i).path gate
  have k := run_joint gate ht h (r := r) (s := s)
    (a.congr fun i => (t i).symm) (b.congr fun i => (t' i).symm) e f w
  have g := settled p.room.live.le (smaller p)
    (fun i => (u i).fee.run_paid (u i).S) (fun i => (v i).fee.run_paid (v i).S) k ε d
  filter_upwards [g] with i h' z
  have c := unit_box (z.property.trans (smaller p).le)
  rw [← read_eq _ c,← read_eq _ c]
  exact h' _ z.property

theorem Tracing.pull_test (ht : 0 < τ) (a : Tracing p γ D P H₀) : PullTest p := by
  intro M B K ε _ e
  have t : catches (Sample.pull (p := p) (M := M) (D := K)) B ε := by
    apply uniform_of_shared
    intro u v x y _ _ w
    exact (pull_match a.gate ht (fun n => (a.limits n).2) x y w e).exists
  obtain ⟨δ,d,h,q⟩ := t
  refine ⟨δ,d,h,?_⟩
  intro n m c f F v w S S' g g' h h' x y i j r
  exact q ⟨n,F,S,g,x,h,i,v⟩ ⟨m,F,S',g',y,h',j,v⟩ c f rfl w r

theorem Tracing.of_add (ht : 0 < τ) (a : Tracing p γ D P H₀) (k : AddTest p) :
    YMCS.Descent.FixedSteps p H₀ :=
  a.sufficient ⟨physical_analytic p,a.pull_test ht,k⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
