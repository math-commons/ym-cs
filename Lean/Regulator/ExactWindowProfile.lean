import StepThreshold
import BallExpectation
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Comparison Comparison.Window
open scoped Matrix.Norms.L2Operator
variable {E : Branch l M β τ A} {m H α : ℝ} {w : Allowance} {s : Layer t}
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {δ ε : ℝ} {V : Field M} {D₀ : Window l M}
  {J : Laws (fine l M)} {T : Profile (fine l M)} {z : Allowance}

def integrateProfile (T : Profile (fine l M)) {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U)) (ε δ : ℝ) (i : LawIndex) :=
  stationaryFactor volume W ε (δ/ε) • ∫ X, restoreGaussian X •
    (haarSin (offset W ε X) • (kernel l M (heat τ ε) (Comparison.displaced W ε X) V •
      T.val i (Comparison.displaced W ε X))) ∂YMCS.Conditioned.product volume (δ/ε)

theorem integrate_exact {U : Field (fine l M)} {W : Form (Slice.bare l M τ A V U)}
    (n : Nested w D₀ W ε δ) (p : 0 < ε) (a : 0 < δ) (h : 0 ≤ heat τ ε)
    (g : J.Regular) (e : T.exact J) (f : region (fine l M) w ⊆ T.Q) (i : LawIndex) :
    component (J.out D₀.cut h) i V = integrateProfile T W ε δ i := by
  rw [Forest.component_out,Identifies.integral volume n.identifies p (div_pos a p)
    (Forest.component_admitted g i),integrateProfile]
  congr 1
  apply integral_congr_ae
  filter_upwards [product_ae (l := l) (M := M) volume (div_pos a p)] with X x
  rw [e _ (f (n.high X x)) i]

def nextProfile (T : Profile (fine l M)) (c : WindowStep w z E D₀ ε δ) : Profile M where
  Q := region M z
  val i V := if v : V ∈ region M z
    then integrateProfile T (Classical.choice (c.forms V v)) ε δ i else 0

theorem step_exact (c : WindowStep w z E D₀ ε δ) (p : 0 < ε) (a : 0 < δ) (h : 0 ≤ heat τ ε)
    (g : J.Regular) (e : T.exact J) (f : region (fine l M) w ⊆ T.Q) :
    (nextProfile T c).exact (J.out D₀.cut h) := by
  intro V v i
  change V ∈ region M z at v
  simp only [nextProfile,dif_pos v]
  exact integrate_exact (c.exact V v _) p a h g e f i

end
end YMCS.Torus.Vacuum.Slice.Continuation
