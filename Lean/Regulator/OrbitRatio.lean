import OrbitClaim
import TwinLog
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

def periodicRatio (p : Setup l τ k) (γ D F : ℝ) (n : ℕ) (M N : Shape) :=
  2*log ‖periodicZ p γ D F n M‖ - log ‖periodicZ p γ D F n N‖

lemma Succeeds.compare (h : Succeeds p γ D F n M x) (u : Succeeds p γ D F n N x)
    (v : 5 ≤ x) (b : Forest.count N = 2*Forest.count M) (f : 0 < F)
    (q : CenterWindow p γ D a σ F) (j : SideFloor a F M) (s : Rect M N) :
    |periodicRatio p γ D F n M N - (2*rawLog l k M F n - rawLog l k N F n)| ≤
      12*exp (-(4*x)) + Forest.count N*exp (-(σ*F)) := by
  obtain ⟨_,_,_,J,_,_,i,d,c,_⟩ := h
  obtain ⟨_,_,_,J',_,_,i',d',c',_⟩ := u
  have t : 2*exp (-(4*x)) ≤ 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [add_one_le_exp (4*x),v]
  have y := (ObservationGrid.restored_log c t).2
  have z := (ObservationGrid.restored_log c' t).2
  have g := signed_center_price i i' d d' b f q j s
  unfold periodicRatio
  rw [abs_le] at y z g ⊢
  constructor <;> linarith only [y,z,g]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
