import UnitRebase
import NewtonFit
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
variable {R : ℝ} {Qhist : ℝ → ℕ → Shape → ℂ}
variable {Q₀ : Shape → ℂ} {f₀ : Shape → ℝ}

variable {δ₁ B₀ : ℝ}

def centerAt (l : ℕ+) (k : ℤ) (cen : ℝ → ℕ → LawIndex → ℂ) (F : ℝ) (n : ℕ) :=
  normalizedCenter l k F n (cen F n .signed)

def payment (l : ℕ+) (k : ℤ) (Qhist : ℝ → ℕ → Shape → ℂ) (R : ℝ) (cen : ℝ → ℕ → LawIndex → ℂ)
    (F : ℝ) (n : ℕ) :=
  displace R F (Qhist F n) (centerAt l k cen F n)

def ReadingRange (l : ℕ+) (k : ℤ) (Qhist : ℝ → ℕ → Shape → ℂ) (R j : ℝ) (cen : ℝ → ℕ → LawIndex → ℂ) :=
  ∀ᶠ F in atTop, FitsIndex R F ∧ ∀ n, centerAt l k cen F n ≠ 0 ∧
    Reads R F (exp (-(j*F))) (centerAt l k cen F n) (excess l k F n) (Qhist F n)

lemma DirectEvaluation.small (h : DirectEvaluation p γ D V cen)
    (s : CommonScalar p γ D σ T₀ cen) (a : 0 < R) (b : 8*R^3 ≤ V*fraction R) :
    ∃ j, 0 < j ∧ ReadingRange l k (periodicZ p γ D) R j cen := by
  obtain ⟨j,t,w⟩ := h R a
  refine ⟨j,t,?_⟩
  filter_upwards [w,eventually_ge_atTop p.B,higher 3 a] with F g f y
  refine ⟨y,fun n => ⟨div_ne_zero (s F f n .signed).1 (Complex.exp_ne_zero _),?_⟩⟩
  have z := zero_lt_one.trans_le (p.large.trans f)
  intro M u
  exact g M ⟨u.1,u.2.trans (mul_le_mul_of_nonneg_right b (by positivity))⟩ n

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
