import UnitProtocol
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
lemma Adjacent.rescale (h : Adjacent A (α*δ) (Complex.exp (x:ℂ)))
    (v : Adjacent B (α^n*β) (Complex.exp (y:ℂ))) :
    Adjacent (B+n*A) (β/δ^n) (Complex.exp ((y-n*x:ℝ):ℂ)) := by
  have s : α ≠ 0 := left_ne_zero_of_mul (h.rev.live (Complex.exp_ne_zero _))
  have g := v.quot (h.power n)
  rw [mul_pow,mul_div_mul_left _ _ (pow_ne_zero n s),← Complex.exp_nat_mul,← Complex.exp_sub] at g
  rwa [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]

lemma Adjacent.recover (h : Adjacent A (α*δ) (Complex.exp (x:ℂ)))
    (v : Adjacent B ζ (α^n/Complex.exp (y:ℂ)))
    (e : Adjacent C β (Complex.exp ((y-n*x:ℝ):ℂ))) :
    Adjacent (B+n*A+C) (ζ*(δ^n*β)) 1 := by
  have m := (h.power n).scale (Complex.exp (y:ℂ))⁻¹
  rw [mul_pow,← Complex.exp_nat_mul] at m
  have q := v.scale (δ^n)
  rw [show δ^n*(α^n/Complex.exp (y:ℂ)) = (Complex.exp (y:ℂ))⁻¹*(α^n*δ^n) by ring] at q
  have u := (q.trans m).mul e
  rw [Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast,mul_assoc (Complex.exp _)⁻¹,
    ← Complex.exp_add,add_sub_cancel,inv_mul_cancel₀ (Complex.exp_ne_zero _),mul_comm (δ^n),
    mul_assoc ζ] at u
  exact u

def samples (R F : ℝ) (Q : Shape → ℂ) : Table := fun x y t =>
  let M := Torus.Bridge.Chart.dim t x y
  ((inlet R F Q M)/(siteFactor R F Q ^ volumeNat M)).re

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
