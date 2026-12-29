import LoopMarkedExitFar
/-!
# Retain the original acceptance and ball tests while reducing the scalar threshold
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Selection
open YMCS.Descent YMCS.Torus.Vacuum
open Slice Slice.Continuation Combined Combined.Axial RegularCover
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

open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}


variable {z₀ : ℕ → Level} {book : Ledger z₀} {i : ℕ}
  {v : Level} {I J : Laws v.grid} {T' : Profile v.grid}


open YMCS.Torus.ObservationGrid YMCS.Torus YMCS.Depth
open ScoreRows.Propagation.Assembly.Smoothing.MatrixData.RootGauge
open Stable
open Forest.Fold (roomier)
variable {ξ Z μ₁ H₁ r₀ t₀ : ℝ} {Y : Axis → Series Smoothing.Index}
    (ht : 0 < τ) (w₀ : WallDisk a Y) (z₁ : 0 ≤ Z)
    (space : StageRange l τ Z μ₁ a r₀ t₀) (x₀ : ξ ≤ 1/4)
    (h₁ : Offered l τ Z μ₁ H₁) {S : LadderScheme l τ k} {X : Companion}
    (f : X.ready S.setup.s₁ S.setup.s₂ S.setup.t a ξ r₀ t₀)
    (range : MarkedRange S X)


variable {B₀ H₂ β H₃ : ℝ}
    (room : Slot.Funds S.setup Z μ₁ H₂)
    (rt : rateOut S.setup.s₂ ≤ r₀)
    (env : Slot.Envelope S.setup.s₂ (rateOut S.setup.s₂) B₀
      (Slot.budget S.setup H₁ H₂))




def lowerSetup (p : Setup l τ k) (r : ℝ) (pr : 0 < r) (le : r ≤ p.r₀) : Setup l τ k :=
  { p with
    r₀ := r
    small := pr
    run := by
      intro n M β h
      obtain ⟨z,W,x,y,u,v,a⟩ := p.run n M β h
      exact ⟨z,W,x,y,u,v,a.lower le⟩ }

def Listed (p : Setup l τ k) (γ D : ℝ) (X : Companion) (n : ℕ) (z : ℕ → Level) :=
  markedData p γ D X n z ∧
  HistoryTests p.s₁ p.s₂ p.R p.K p.t p.a p.b p.c p.d p.ε τ p.L p.T k
    n z p.m p.r₀ p.C p.c₀ p.t₀

theorem carry_tests {P : ℝ} {H₀ : ℕ} {r : ℝ} (pr : 0 < r) (le : r ≤ p.r₀)
    (u : WithFibers X p γ D P H₀) :
    Along (lowerSetup p r pr le) (Listed p γ D X) ∧
    Equipped (lowerSetup p r pr le) γ D := by
  have h : Along (lowerSetup p r pr le) (Listed p γ D X) := by
    intro n M β q
    obtain ⟨z,W,x,y,v,c,⟨a,b⟩⟩ := u.along n M β q
    exact ⟨z,W,x,y,v,c,⟨a,b⟩,b.lower le⟩
  refine ⟨h,?_⟩
  intro n M β q
  obtain ⟨z,W,x,y,v,c,⟨a,_⟩,b⟩ := h n M β q
  exact ⟨z,W,x,y,v,c,a.1,b⟩

#print axioms lowerSetup
#print axioms Listed
#print axioms carry_tests
end YMCS.Torus.WilsonLoop.Marked.Ball.Selection
