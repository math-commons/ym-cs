import UnitPackage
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
open Forest (ph ph_mul ph_exp ph_positive)
open scoped ComplexOrder

lemma Adjacent.mul (e : Adjacent A α β) (a : Adjacent B δ ζ) :
    Adjacent (A+B) (α*δ) (β*ζ) := by
  obtain ⟨w,g,u⟩ := e
  obtain ⟨v,d,r⟩ := a
  exact ⟨w+v,(norm_add_le ..).trans (add_le_add g d),by
    rw [u,r,Complex.exp_add]; ring⟩

lemma Adjacent.scale (e : Adjacent A α β) (z : ℂ) : Adjacent A (z*α) (z*β) := by
  obtain ⟨w,g,u⟩ := e
  exact ⟨w,g,by rw [u,mul_assoc]⟩

lemma ph_pow (z : ℂ) (m : ℕ) : ph (z^m) = ph z ^ m := by
  simp [ph,div_pow,norm_pow]

lemma ph_unit (v : α ≠ 0) : ph α ≠ 0 := norm_ne_zero_iff.mp (by
  rw [Forest.norm_ph v]; exact one_ne_zero)

lemma Adjacent.orientation (v : α ≠ 0)
    (e : Adjacent A (α^n * β) (Complex.exp (x:ℂ))) :
    Adjacent A (ph β) ((ph α)⁻¹^n) := by
  obtain ⟨w,g,u⟩ := e
  have j := congrArg ph u
  rw [ph_mul,ph_pow,ph_mul,ph_exp,Complex.ofReal_im,Complex.ofReal_zero,mul_zero,
    Complex.exp_zero,one_mul,ph_exp] at j
  refine ⟨Complex.I*w.im,?_,?_⟩
  · rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (Complex.abs_im_le_norm _).trans g
  rw [inv_pow,← j,inv_mul_cancel_left₀ (pow_ne_zero _ (ph_unit v))]

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
