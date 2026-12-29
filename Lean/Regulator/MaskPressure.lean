import MaskLimit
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

variable {ι : Type*} {L : Filter ι} {s : ι → ℝ} {depth : ι → ℕ} {h : ℕ}

theorem normalized_log [L.NeBot] (hl : 2 ≤ l.val)
    (v : 0 < d) (w : 0 < σ) (along : Along p (p.dataAt γ D))
    (valid : ∀ᶠ F in atTop, ValidAt p γ D D' A V d a σ F)
    (q : 0 < B) (u : Tendsto s L (𝓝 B)) (z : Tendsto depth L atTop)
    (x : ∀ᶠ i in L, WindowSize a V (s i) M) (y : ∀ᶠ i in L, WindowSize a V (s i) N)
    (t : HasFixed p γ D D' A d M s depth L) (c : HasFixed p γ D D' A d N s depth L) :
    ∃ r, Tendsto (fun i => fullAt l k M s depth i -
      count M/count N * fullAt l k N s depth i) L (𝓝 r) :=
  Torus.Pressure.convergence (calibration hl v w along valid q u z x y t c)

/-- The same construction on a grid, its reference and an auxiliary
common cover. The two small boxes have no arithmetic relation except
compatibility with the same blocking. -/
def Masked (p : Setup l τ k) (γ D : ℝ) :=
  PhysicalResult p γ D ∧ ∃ D' V d, CapControl p γ D D' V d

theorem masked (h : TestedCoupled l τ k) (hl : 32 ≤ l.val) (ht : 0 < τ) :
    ∃ (p : Setup l τ k) (γ D : ℝ), Masked p γ D := by
  obtain ⟨q,γ,A,C,μ,w,ready⟩ := setup_both h
  obtain ⟨p,m,f,b,r⟩ := choose_inner w ready
  obtain ⟨_,_,_,_,_,s⟩ := r.ready_along hl ht b
  exact ⟨p,γ,A,physical hl ht b s,_,control hl ht b s f⟩

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
