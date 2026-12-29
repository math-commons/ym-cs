import EvaluateMoving
import CenterFactor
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

open ScoreRows.Propagation.Assembly.Moving (SeriesMat geo)
variable {F : Entries l M → Series (Letter l M)} {E : Branch l M β τ A}
    {α m H : ℝ} {s : Layer t}
open ScoreRows.Propagation.Assembly.Moving (Op mat apply_op)
variable {Z V : SeriesMat l M} {z δ : ℝ} {g : 0 < r}
  {P : MatrixAllowance l r m H s} (j : Realization g P B E)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ) (hu : Propagation.Box u) (hx : Propagation.Box x)
variable (p : 0 < t) (a : t ≤ 1/2) (f : HighFits P d z δ)
  (h : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (O : Op l M) (ev : YMCS.Jacobian.read (unitPoint u hu) V = mat O)

open ScoreRows.Propagation.Assembly.Moving
variable {m₁ H₁ ε : ℝ} (S : Scale l m₁ H₁)

open YMCS.Vertices Comparison
variable (T : Parameters) (Y : Modes l M)
  {U : Field (fine l M)} {R : Field M}
  (W : Form (Slice.bare l M τ (normalizedAction β A) R U))
  {J : Field (fine l M) → ℂ} {c : ℂ}

lemma wave_source :
    ScoreRows.vector (atSource S T Y) =
      (T.t / scaleHigh S) • (WithLp.toLp 2 Y : Space2 l M) := rfl

theorem source_jump :
    jump (HighForm.root W.symm) (scaleHigh S) (atSource S T Y) = offset W T.t Y := by
  rw [jump,wave_source,map_smul,smul_smul,mul_div_cancel₀ _ (positive_high S).ne']
  rfl

lemma free_source :
    freeTerm (scaleHigh S) (atSource S T Y) =
      T.t^2 * (‖(WithLp.toLp 2 Y : Space2 l M)‖^2 / 2) := by
  rw [freeTerm,wave_source,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  have d := positive_high S
  field_simp

lemma free_units (hb : 0 < β) (step : β*T.t^2 = (l.val:ℝ)) :
    let L := Slice.bare l M τ (normalizedAction β A) R U
    let Z := Comparison.displaced W T.t Y
    (T.t^2)⁻¹ * (-(L (offset W T.t Y) - L 0 - freeTerm (scaleHigh S) (atSource S T Y))) =
      -(A Z - A U) + (distance l M U R - distance l M Z R)/(τ*T.t^2) +
        ‖(WithLp.toLp 2 Y : Space2 l M)‖^2 / 2 := by
  have d := T.tp
  have aux (u v y z b : ℝ) :
      (T.t ^ 2)⁻¹ * -(l.val * (u/β) + y/τ - (l.val * (v/β) + z/τ) - T.t^2*b) =
        -(u-v) + (z-y)/(τ*T.t^2) + b := by
    rw [← step,div_eq_mul_inv (z-y),_root_.mul_inv_rev]
    field_simp
    ring
  dsimp only
  rw [Slice.bare,Slice.bare,show (0:Space2 l M).ofLp = 0 from rfl,still,free_source]
  exact aux _ _ _ _ _

end
end YMCS.Torus.Vacuum.Slice.Continuation
