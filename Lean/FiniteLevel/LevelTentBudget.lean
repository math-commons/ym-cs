import LevelTentCut
/-!
# Pointwise inside and outside bounds using a common charge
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
def bound (a r : ℝ) (N : ℕ) (b : ℝ) := 9 * exp (12*a) * target a r N b

lemma target_nn (ha : 0 < a) (hb : 0 ≤ b) (r : ℝ) (N : ℕ) :
    0 ≤ target a r N b :=
  add_nonneg (mul_nonneg (fee_pos ha).le hb)
    (mul_nonneg (exp_pos _).le (sq_nonneg _))

lemma inner (ha : 0 < a) (hb : 0 ≤ b) (r : ℝ) (N : ℕ) (hj : (j:ℝ) ≤ u) :
    ((6*((j+1:ℕ):ℝ)+1)^2 * cap a (j+1) b)^2 ≤ exp (12*a*u) * bound a r N b := by
  refine (payment hb ha (j+1)).trans ?_
  rw [Nat.cast_add,Nat.cast_one,mul_add,mul_one,exp_add,mul_assoc]
  have p₀ := fee_pos ha
  have h₀ : 0 ≤ target a r N b := target_nn ha hb _ _
  refine mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hj (by positivity))) ?_
    (by positivity) (exp_pos _).le
  exact mul_le_mul (by linarith [exp_pos (12*a)] : exp (12*a) ≤ 9*exp (12*a))
    (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (sq_nonneg _)))
    (by positivity) (by positivity)

lemma outer (ha : 0 < a) (hb : 0 ≤ b)
    (enough : r^2 ≤ exp (12*a*(m+1)) * target a r n b) (hj : (m:ℝ) ≤ u) :
    (3*r)^2 ≤ exp (12*a*u) * bound a r n b := by
  have h₀ := target_nn ha hb r n
  have c₀ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (add_le_add_left hj 1) (show 0 ≤ 12*a by positivity))) h₀
  have z₀ := enough.trans c₀
  rw [mul_add,mul_one,exp_add] at z₀
  unfold bound
  linarith only [z₀]

#print axioms inner
#print axioms outer

end Tent

end YMCS.Level.PureGuard
