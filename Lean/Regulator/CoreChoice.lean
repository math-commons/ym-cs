import MaskRead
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

def chosenCore (p : Setup l τ k) (D F : ℝ) (J : Laws M) : CoreRows M :=
  if h : ∃ X, DescribesAt p D F J X then h.choose else ⟨0,0⟩

def actualCore (p : Setup l τ k) (γ D D' A d F : ℝ) (M : Shape) (n : ℕ) :=
  chosenCore p D F (selected p γ D D' A d F M n)

lemma DataAt.chosen {J : Laws M} (z : DataAt p γ D D' A d M F n J) (g : 0 < n) :
    DescribesAt p D F J (chosenCore p D F J) := by
  have h := z.2.2.2.2.1 g
  rw [chosenCore,dif_pos h]
  exact h.choose_spec

lemma DescribesAt.ratio {J : Laws M} {X : CoreRows M}
    (z : DescribesAt p D F J X) {w : AngleSlot M → ℝ} (r : ‖w‖ ≤ p.c) :
    J.a (expPoint p.t w)/J.a 1 =
      Complex.exp (X.atAngle p.t F w-X.atAngle p.t F 0) *
        (determinant k (expPoint p.t w)/determinant k (1 : Field M)) := by
  obtain ⟨_,_,c,v,g⟩ := z
  have u := g 0 (by rw [norm_zero]; exact p.room.live.le)
  rw [exp_zero] at u
  rw [g w r,u,Complex.exp_sub,div_mul_div_comm, mul_assoc c,mul_assoc c,
    mul_div_mul_left _ _ v]

lemma smaller (p : Setup l τ k) : p.c < 1 :=
  p.room.strict.trans_le (p.room.stays.trans (p.ad.trans p.hd).le)

end RegularCover

end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
