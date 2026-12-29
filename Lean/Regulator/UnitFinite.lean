import UnitTotal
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
variable {Q₀ : Shape → ℂ} {f₀ : Shape → ℝ}

variable {δ₁ B₀ : ℝ}

variable {j₁ L : ℝ}
variable {Qhist : ℝ → ℕ → Shape → ℂ}
def Accepts (p : Setup l τ k) (γ D R d F : ℝ) (n : ℕ) (W : Shape → ℂ) :=
  ∀ M, WindowSize R (8*R^3) F M →
    ∃ J, ReadAt p γ D M F n J ∧
      ‖1-removed l k F n J * W M‖ ≤ 2*exp (-(d*F))

def Measurements (p : Setup l τ k) (γ D R d : ℝ) (Qhist : ℝ → ℕ → Shape → ℂ) :=
  ∀ᶠ F in atTop, ∀ n, Accepts p γ D R d F n (Qhist F n)

def FiniteInputs (p : Setup l τ k) (γ D R d : ℝ) (Qhist : ℝ → ℕ → Shape → ℂ) :=
  ∀ᶠ F in atTop, ∀ n M, WindowSize R (8*R^3) F M →
    ∃ J, ReadAt p γ D M F n J ∧ Qhist F n M = reducedZ p J ∧
      ‖1-removed l k F n J * Qhist F n M‖ ≤ 2*exp (-(d*F))

lemma FiniteInputs.read (e : FiniteInputs p γ D R d Qhist) :
    Measurements p γ D R d Qhist := by
  filter_upwards [e] with F h n M m
  obtain ⟨J,q,_,v⟩ := h n M m
  exact ⟨J,q,v⟩

theorem CapControl.inputs (h : CapControl p γ D D' V d) (a : 0 < R) (b : 8*R^3 ≤ V) :
    ∃ Qhist, FiniteInputs p γ D R (d/8) Qhist := by
  obtain ⟨A,_,_,g⟩ := h.2.2.2 R a
  let z (F : ℝ) (n : ℕ) (M : Shape) :=
    if u : ∃ J, DataAt p γ D D' A d M F n J then reducedZ p u.choose else 0
  refine ⟨z,?_⟩
  filter_upwards [g,eventually_gt_atTop (0:ℝ)] with F e f n M m
  have t := (e.2.2 M ⟨m.1,m.2.trans (mul_le_mul_of_nonneg_right b (by positivity))⟩).2 n
  unfold z
  rw [dif_pos t]
  exact ⟨_,t.choose_spec.1,rfl,t.choose_spec.cap.1⟩

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
