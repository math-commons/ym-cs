import UnitLevel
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

variable {α β δ ζ : ℂ} {S h : ℝ}

variable {W : Shape → ℂ} {i : LawIndex} {j₀ : ℕ}

variable {cen : ℝ → ℕ → LawIndex → ℂ}
open Torus.ObservationGrid (SurfaceBound)
open Torus.Bridge.Chart (area)
open YMCS.Torus.ShortTrace
variable {R : ℝ}
def inlet (R F : ℝ) (Q : Shape → ℂ) (M : Shape) :=
  if WindowSize R (8*R^3) F M then Q M else 0

def siteFactor (R F : ℝ) (Q : Shape → ℂ) :=
  calibrate (inlet R F Q) ⌈R*F⌉₊

def displace (R F : ℝ) (Q : Shape → ℂ) (α : ℂ) :=
  log ‖α‖ + levelPrice (inlet R F Q) ⌈R*F⌉₊

def FitsIndex (R F : ℝ) := 3 ≤ R*F

lemma index_bounds (g : FitsIndex R F) :
    R*F ≤ (⌈R*F⌉₊:ℝ) ∧ (⌈R*F⌉₊:ℝ)+2 ≤ 2*R*F := by
  unfold FitsIndex at g
  exact ⟨Nat.le_ceil _,by linarith only [g,Nat.ceil_lt_add_one (show 0 ≤ R*F by linarith)]⟩

lemma index_window (g : FitsIndex R F) (a : SideFloor 1 ⌈R*F⌉₊ M)
    (u : Forest.count M ≤ (⌈R*F⌉₊+2:ℝ)^3) : WindowSize R (8*R^3) F M := by
  have h := index_bounds g
  refine ⟨fun i => h.1.trans (by simpa using a i),u.trans ?_⟩
  exact (pow_le_pow_left₀ (by positivity) h.2 3).trans_eq (by ring)

lemma reference_index (g : FitsIndex R F) :
    WindowSize R (8*R^3) F (reference ⌈R*F⌉₊) := by
  have x (j : ℕ) : (j:ℝ) ≤ (low j).val := by simp [low]
  have y (j : ℕ) : ((low j).val:ℝ) ≤ j+2 := by simp [low]
  exact index_window g (tile4_floor (x _) (x _) (x _)) (tile4_bound (y _) (y _) (y _))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
