import LiftFixed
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

variable {P : AngleBox M p.c → ℂ} {Q' : AngleBox N p.c → ℂ}

lemma cover_base (s : Rect M N) :
    pulledBox s (origin p M) = origin p N :=
  Subtype.ext (map_zero (pulled s))

lemma Anchor.exact_log (x : Anchor p J P) (y : Anchor p J' Q')
    {E : AngleBox M p.c → ℂ} {ξ : ℂ} (c : Continuous E)
    (e : ∀ u : AngleBox M p.c, (J.a (expPoint p.t u.val))^s.degree =
      J'.a (s.copy (expPoint p.t u.val))*ξ*Complex.exp (E u)) :
    ∀ u, (s.degree:ℂ)*P u - Q' (pulledBox s u) = E u - E (origin p M) := by
  have b : J.a 1 ^ s.degree = J'.a 1 * ξ * Complex.exp (E (origin p M)) := by
    have t := e (origin p M)
    rw [show (origin p M).val = 0 by rfl,Continuation.exp_zero,
      show s.copy 1 = 1 by rfl] at t
    exact t
  suffices (fun u => (s.degree:ℂ)*P u - Q' (pulledBox s u)) =
      (fun u => E u-E (origin p M)) from congrFun this
  refine forced (p := p) ((continuous_const.mul x.1).sub (y.1.comp (pulled_cont s)))
    (c.sub continuous_const) ?_ ?_
  · simp only [cover_base,x.2.1,y.2.1,mul_zero,sub_self]
  intro u
  rw [Complex.exp_sub,Complex.exp_sub,div_eq_div_iff (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)]
  apply mul_left_cancel₀ (pow_ne_zero s.degree x.2.2.1)
  rw [← mul_assoc,Complex.exp_nat_mul,← mul_pow,← x.2.2.2,e,b]
  have d := y.2.2.2 (pulledBox s u)
  rw [show expPoint p.t (pulledBox s u).val = s.copy (expPoint p.t u.val) by rfl] at d
  rw [d]
  ring

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
