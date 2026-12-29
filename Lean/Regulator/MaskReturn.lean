import MaskAccurate
import CoreRead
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

theorem accurate_on_flat {I J : Laws M}
    (q : 0 < F) (g : 5 ≤ d/32*F)
    (tr : I.trace = Z (inputGrid l n M) (F*l.val^n) k)
    (e : relativeMass l k M F n (I.sub J).mass ≤ exp (-(d/8*F)))
    (c : relativeMass l k M F n J.mass ≤ exp (d/16*F))
    (o : relativeMass l k M F n ((Forest.exterior M p.r₀).variation J) ≤ exp (-(d/8*F))) :
    I.Reliable (J.inner p.r₀) (d/32*F) := by
  have u : 0 < ‖I.trace‖ := by rw [tr]; exact source_pos l k M q n
  have t : (Z (inputGrid l n M) (F*l.val^n) k).re = ‖I.trace‖ := by
    rw [tr]
    exact (Bridge.Chart.signed_norm (by positivity : 0 ≤ F*l.val^n) k _).symm
  rw [relativeMass,t] at e c o
  apply Laws.reliable g u
  · rw [show 4*(d/32*F) = d/8*F by ring,two_mul]
    refine (div_le_div_of_nonneg_right (I.inner_diff J _) u.le).trans ?_
    rw [add_div]; exact add_le_add e o
  rw [show 2*(d/32*F) = d/16*F by ring]
  exact (div_le_div_of_nonneg_right (J.inner_mass _) u.le).trans c

/-- Absolute scalar relative to the original signed integral at a fixed
stop. It may depend strongly on the observation grid. -/
def chargeAt (p : Setup l τ k) (D A F : ℝ) (M : Shape) :=
  exp (A*(count M/F^3) + 15*p.transport*(count M/F^3)*F - Forest.floorLog M p.C 0 D (√F))

def DataAt (p : Setup l τ k) (γ D D' A d : ℝ) (M : Shape) (F : ℝ)
    (n : ℕ) (J : Laws M) :=
  ReadAt p γ D M F n J ∧ J.live 1 ∧
    ‖J.a 1‖/‖(source l k M F n).trace‖ ≤ chargeAt p D' A F M ∧
    Gate p.t ∧ (0 < n → ∃ X, DescribesAt p D F J X) ∧
    ∃ I : Laws M, Run (source l k M F n) I J ∧
      I.trace = Z (inputGrid l n M) (F*l.val^n) k ∧
      I.Reliable (J.inner p.r₀) (d/32*F)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
