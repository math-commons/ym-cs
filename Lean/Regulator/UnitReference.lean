import UnitReading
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

variable {j₁ L : ℝ}
lemma reference_box (u : FitsIndex R F) :
    ∃ i : ℕ, bandIndex R (2*R) F i ∧ reference ⌈R*F⌉₊ = Torus.Bridge.Chart.dim i i i := by
  let d := low ⌈R*F⌉₊
  have h := index_bounds u
  have b : bandIndex R (2*R) F d.val := by
    unfold bandIndex
    rw [show d.val = ⌈R*F⌉₊+1 by rfl,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith only [h.1,h.2]
  have z : Torus.Bridge.Chart.length d.val = d := PNat.eq (length_val d.pos)
  refine ⟨d.val,b,?_⟩
  rw [Torus.Bridge.Chart.dim,z]
  rfl

lemma ReadingRange.shift (h : ReadingRange l k Qhist R j₁ cen) (s : SurfaceBound k)
    (a : 0 < R) (v : 0 < j₁) : SmallShift (payment l k Qhist R cen) := by
  obtain ⟨C,u,c⟩ := price_area l k s a
  let B := C*(2*R*(2*R)+2*R*(2*R)+2*R*(2*R))
  refine ⟨(1+B)/R^3,by unfold B; positivity,?_⟩
  filter_upwards [h,c,eventually_gt_atTop (0:ℝ)] with F y b f n
  obtain ⟨j,x,e⟩ := reference_box y.1
  obtain ⟨q,r⟩ := y.2 n
  refine r.size y.1 q a ?_ (exp_le_one_iff.mpr (by linarith only [mul_pos v f]))
  have t := b (dim_floor a f x x x) n
  rw [price_source] at t
  rw [e]
  exact t.trans (mul_le_mul_of_nonneg_left (dim_price a f x x x) u.le)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
