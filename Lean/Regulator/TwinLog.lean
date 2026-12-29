import TwinCenter
import TwinSelect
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

open ObservationGrid (restored_log)

/-- Both cap integrals use only the upper law. -/
def singleLog (p : Setup l τ k) (s : Rect M N) (J' : Laws N) :=
  2*log ‖rootZ p s J'‖ - log ‖reducedZ p J'‖

lemma Paid.difference (w : Paid p γ D F n s J' x)
    (t : ReadAt p γ D N F n J') (u : J'.a 1 ≠ 0)
    (c : ‖1-removed l k F n J'*reducedZ p J'‖ ≤ y) (i : x ≤ 1/2) (j : y ≤ 1/2)
    (b : Forest.count N = 2*Forest.count M) (f : 0 < F)
    (q : CenterWindow p γ D a σ F) (h : SideFloor a F M) :
    rootZ p s J' ≠ 0 ∧ reducedZ p J' ≠ 0 ∧
      |singleLog p s J' - (2*rawLog l k M F n - rawLog l k N F n)| ≤
        4*x + 2*y + Forest.count N*exp (-(σ*F)) := by
  obtain ⟨_,_,J,v,g,e⟩ := w
  obtain ⟨p₁,p₂⟩ := restored_log e i
  obtain ⟨p₃,p₄⟩ := restored_log c j
  have a := signed_center_price v t g u b f q h s
  refine ⟨p₁,p₃,?_⟩
  unfold singleLog
  rw [abs_le] at p₂ p₄ a ⊢
  constructor <;> linarith only [p₂,p₄,a]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
