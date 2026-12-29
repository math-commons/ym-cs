import RectLimit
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

lemma combine {w C X Y Z : ℝ} (u : 0 ≤ w) (v : w*Y = X) (e : Y = 2*Z)
    (s : |x-X*T| ≤ X*C) (t : |y-Y*T| ≤ Y*C) (h : |z-Z*T| ≤ Z*C) :
    |remainder w x y z| ≤ 16*X*C := by
  have r : remainder w x y z =
      (x-X*T) + w*(14*(z-Z*T) - 8*(y-Y*T)) := by rw [← v,e,remainder]; ring
  rw [r]
  obtain ⟨p,q⟩ := abs_le.mp s
  obtain ⟨a,b⟩ := abs_le.mp t
  obtain ⟨c,d⟩ := abs_le.mp h
  have i : w*(Y*C) = X*C := by rw [← mul_assoc,v]
  have j : 2*(w*(Z*C)) = X*C := by rw [← i,e]; ring
  apply abs_le.mpr
  constructor <;> linarith only [p,q,mul_le_mul_of_nonneg_left a u,
    mul_le_mul_of_nonneg_left b u,mul_le_mul_of_nonneg_left c u,mul_le_mul_of_nonneg_left d u,i,j]

theorem PressureWindow.three (s : PressureWindow p Q σ T₀) (r : Along p Q)
    (f : p.B ≤ F) (a : T₀ ≤ T) (b : F ≤ exp (σ*T/2)) (v : count G = 2*count H)
    (m₀ : SideFloor 1 T M) (g₀ : SideFloor 1 T G) (h₀ : SideFloor 1 T H)
    (t : Observed p Q M F n x) (c : Observed p Q G F n y) (h : Observed p Q H F n z) :
    |remainder (count M/count G) x y z| ≤ 32*count M*exp (-(σ*T)) := by
  have w := div_pos (Forest.count_pos M) (Forest.count_pos G)
  refine (combine w.le (div_mul_cancel₀ _ (Forest.count_pos G).ne') v
    (s.absolute r f a b m₀ t) (s.absolute r f a b g₀ c) (s.absolute r f a b h₀ h)).trans_eq ?_
  ring

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
