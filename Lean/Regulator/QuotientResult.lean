import QuotientLoss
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

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

variable {X : OutputSeries M} {Y : OutputSeries N} {i : LawIndex}


structure FullBound (p : Setup l τ k) (σ T : ℝ) (s : Rect M N)
    (X : OutputSeries M) (Y : OutputSeries N) : Prop where
  disk : LocalBound s X Y (p.c/6) (charged p σ T)
  rays : ∀ z : AngleSlot M → ℂ, ‖z‖ ≤ 1 → ∀ j : ℕ,
    ‖iteratedDeriv j (fun w : ℂ => analyticDifference s X Y (w • z)) 0‖ ≤
      j.factorial * charged p σ T / (p.c/6)^j
  each : ∀ m, (p.c/6)^deg m * ‖entry m (defectTerms s X Y)‖ ≤ charged p σ T
  all : YMCS.PeriodicCoefficient.total (p.c/6) (defectTerms s X Y) ≤
    totalPrice p σ T (9*Forest.count M+1)

def QuantumResult (p : Setup l τ k) (γ D : ℝ) :=
  (∀ F, p.B ≤ F → ∀ n M, ∃ J, ReadAt p γ D M F n J ∧ ∀ i, ∃ X, QuantumRow p F J i X) ∧
  ∃ σ T₀ : ℝ, 0 < σ ∧ ∀ T, T₀ ≤ T → ∀ F : ℝ, F ≤ exp (σ*T/2) →
    ∀ {M N : Shape} (s : Rect M N), SideFloor 1 T M → ∀ n {I : Laws M} {J : Laws N},
      ReadAt p γ D M F n I → ReadAt p γ D N F n J →
      ∀ i X Y, QuantumRow p F I i X → QuantumRow p F J i Y → FullBound p σ T s X Y

theorem quantum_result (hl : 16 ≤ l.val) (ht : 0 < τ)
    (b : FoldBudget l k p.t p.c (rateOut p.s₂) γ D K μ)
    (s : Along p (p.dataAt γ D)) : QuantumResult p γ D := by
  obtain ⟨σ,T₀,j,z⟩ := component_window hl ht b
  refine ⟨fun _ f => rows_available b s f,σ,max T₀ 0,j,?_⟩
  intro T u F d M N y v n I J e t i X Y q w
  obtain ⟨e₁,e₂⟩ := max_le_iff.mp u
  have a := mul_nonneg j.le e₂
  have h : LocalBound y X Y (p.c/6) (charged p σ T) := z.complex e₁ a d v y e t q w
  exact ⟨h,h.jets,h.mode,h.total q w a⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
