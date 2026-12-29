import LiftWindow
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

lemma difference_identity {ξ a b x y v w u z : ℂ} {d : ℕ} (h : a ≠ 0)
    (r : (a * Complex.exp x)^d = b * Complex.exp y * ξ * Complex.exp u)
    (s : (a * Complex.exp v)^d = b * Complex.exp w * ξ * Complex.exp z) :
    Complex.exp ((d:ℂ)*(x-v)-(y-w)) = Complex.exp (u-z) := by
  rw [mul_pow] at r s
  rw [Complex.exp_sub,Complex.exp_nat_mul,Complex.exp_sub,div_pow,
    Complex.exp_sub,Complex.exp_sub]
  have i := Complex.exp_ne_zero v
  have j := Complex.exp_ne_zero w
  have k := Complex.exp_ne_zero y
  have l := Complex.exp_ne_zero z
  field_simp
  apply mul_left_cancel₀ (pow_ne_zero d h)
  linear_combination (Complex.exp w*Complex.exp z)*r - (Complex.exp y*Complex.exp u)*s

lemma track_bound {P Q E : AngleBox M p.c → ℂ} {ξ a b : ℂ} {d : ℕ}
    (c : Continuous P) (e : Continuous Q) (f : Continuous E)
    (h : a ≠ 0) (g : ∀ z, ‖E z‖ ≤ T ∧
       (a * Complex.exp (P z))^d = b*Complex.exp (Q z)*ξ*Complex.exp (E z))
    (z : AngleBox M p.c) :
    ‖(d:ℂ)*(P z - P (origin p M))-(Q z - Q (origin p M))‖ ≤ 2*T := by
  have a₀ : (fun u => (d:ℂ)*(P u - P (origin p M))-(Q u - Q (origin p M))) =
      (fun u => E u - E (origin p M)) := by
    apply forced (p := p) ((continuous_const.mul (c.sub continuous_const)).sub
      (e.sub continuous_const)) (f.sub continuous_const)
    · simp
    exact fun u => difference_identity h (g u).2 (g _).2
  rw [congrFun a₀ z,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (g z).1 (g _).1)

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
