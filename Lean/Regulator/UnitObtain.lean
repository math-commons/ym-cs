import UnitFinite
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
theorem readiness (a : 0 < R) (g : 0 < d)
    (q : CommonScalar p γ D σ T₀ cen) (u : 0 < σ) :
    ∃ j, 0 < j ∧ ∀ᶠ F in atTop, FitsIndex R F ∧ ∀ n, centerAt l k cen F n ≠ 0 ∧
      ∀ W, Accepts p γ D R d F n W →
        Reads R F (exp (-(j*F))) (centerAt l k cen F n) (excess l k F n) W := by
  obtain ⟨j,v,t⟩ := separate_charge (mul_pos u a) (show 0 < d/4 by positivity) (8*R^3)
  refine ⟨j,v,?_⟩
  filter_upwards [t,height u a T₀,eventually_ge_atTop p.B,higher 3 a,higher 5 g]
    with F b w f r i
  have z := zero_lt_one.trans_le (p.large.trans f)
  obtain ⟨z₁,z₂,_⟩ := w _ le_rfl
  have m : 2*exp (-(d*F)) ≤ 1/2 := by
    rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)]
    linarith only [i,add_one_le_exp (d*F)]
  refine ⟨r,fun n => ⟨div_ne_zero (q F f n .signed).1 (Complex.exp_ne_zero _),?_⟩⟩
  intro W h M s
  obtain ⟨J,y,o⟩ := h M s
  have l₁ : SideFloor 1 (R*F) M := by simpa [SideFloor] using s.1
  have x := (q F f n .signed).normal z z₁
    (z₂.trans (exp_le_exp.mpr (by linarith only [mul_pos u (mul_pos a z)]))) y l₁
  apply (x.restore (Adjacent.from_one o m) (Complex.exp_ne_zero _)).weaken
  have p₁ := b M s.2
  rw [show 4*(d/4*F) = d*F by ring] at p₁
  rw [← mul_assoc σ R F]
  linarith only [p₁]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
