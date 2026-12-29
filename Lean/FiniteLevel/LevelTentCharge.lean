import LevelTentRotate
/-!
# Exponential charge of nearby plaquettes and its global price
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}
variable {F : Field M → ℝ} {c q : ℝ} {hr : 0 < r}
variable {ht : 0 < t} {D : Field M → ℝ}
variable {s b u η : ℝ}
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.Torus.WilsonLoop.Time.Step YMCS.Marked.FiniteLevel.Depth
open YMCS.Contour YMCS.Marked.FiniteLevel YMCS.Marked.FiniteLevel.FiveBox
open YMCS.Marked.FiniteLevel.FiveBox.SiteCut.Positive
open scoped ENNReal
variable {p₀ : PhaseConstants} {W₀ : Comparison.Window l M} {I₀ : Laws (fine l M)}
variable {m d n₀ j b₀ : ℕ} {v w p δ σ θ z u₀ α D₀ E : ℝ}
  {γ : Grid D₀ θ k l.val} {R : Shape3} {X : ℕ → Record} {x : Record}

variable {i : ℕ} {Y : Shape3 → ℕ → Record} {Q : Shape3 → Prop} {L : ℝ}

open YMCS.LatticePaths
open GaugeCover (Box)

variable {x x₀ x₁ : Site M} {i₀ : Axis} {j₀ : Axis} {f f₀ : Box} {D₁ : ℕ}

namespace Tent
def charge (V : Field M) (x : Site M) (a : ℝ) :=
  ∑ y : Site M × Axis × Axis,
    exp (-a * dist (locate x) (locate y.1)) * (2 * Forest.allFaces V y)

lemma charge_nn (V : Field M) (x : Site M) (a : ℝ) : 0 ≤ charge V x a :=
  sum_nonneg fun _ _ => mul_nonneg (exp_pos _).le (mul_nonneg (by norm_num) (Forest.db _))

theorem bill (V : Field M) (ha : 0 < a) :
    ∑ x, charge V x a ≤ Mixed.volume a * (4 * energy V) := by
  have b₀ (y : Site M) : ∑ x, exp (-a * dist (locate x) (locate y)) ≤ Mixed.volume a := by
    simpa [linksPrice,Mixed.point,fineMark] using linksPrice_sum {(y,0)} ha
  have twice : (∑ y, Forest.allFaces V y) = 2 * energy V := by
    simp only [Fintype.sum_prod_type,Forest.allFaces,Forest.twice,← mul_sum]
    rfl
  unfold charge
  rw [sum_comm]
  calc
    _ ≤ ∑ y, Mixed.volume a * (2 * Forest.allFaces V y) := by
      refine sum_le_sum fun y _ => ?_
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (b₀ _) (mul_nonneg (by norm_num) (Forest.db _))
    _ = _ := by rw [← mul_sum,← mul_sum,twice]; ring

lemma single_face (V : Field M) (x y : Site M) (i j : Axis) (a : ℝ) :
    exp (-a * dist (locate x) (locate y)) * ‖(face V y i j).val-1‖^2 ≤
      charge V x a := by
  rw [wilson_norm]
  have val := single_le_sum (f:=fun z : Site M × Axis × Axis =>
    exp (-a * dist (locate x) (locate z.1)) * (2 * Forest.allFaces V z))
    (fun _ _ => mul_nonneg (exp_pos _).le (mul_nonneg (by norm_num) (Forest.db _)))
    (mem_univ (y,i,j))
  exact val

#print axioms bill
#print axioms single_face

end Tent

end YMCS.Level.PureGuard
