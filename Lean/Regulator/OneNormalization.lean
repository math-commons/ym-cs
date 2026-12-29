import PhysicalDeterminant
import RawDiagonal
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

open MeasureTheory
open ScoreRows.Propagation.Assembly.Moving
variable {m₁ H₁ ε : ℝ} (S : Scale l m₁ H₁)

open YMCS.Vertices Comparison
variable (T : Parameters) (Y : Modes l M)
  {U : Field (fine l M)} {R : Field M}
  (W : Form (Slice.bare l M τ (normalizedAction β A) R U))
  {J : Field (fine l M) → ℂ} {c : ℂ}

variable {Λ : ℝ}

def commonUnit (l : ℕ+) (M : Shape) (τ Λ : ℝ) (T : Parameters) :=
  Angular.factor volume ^ Fintype.card (Free l M) *
    (T.t^(3*Fintype.card (Free l M)) * detUnit l M Λ) *
    YMCS.Conditioned.Z (volume : Measure Colour.Triple) (T.δ/T.t) ^ Fintype.card (Free l M) /
      Slice.normal (heat τ T.t) ^ Fintype.card (Site M × Axis)

lemma common_positive (l : ℕ+) (M : Shape) (τ : ℝ) (p : 0 < Λ) :
    0 < commonUnit l M τ Λ T := by
  have a := T.tp
  have b := Angular.mass volume (div_pos (T.tp.trans_le T.td) T.tp)
  have c := Angular.factor_pos volume
  have d := Slice.normal_pos (heat τ T.t)
  unfold commonUnit detUnit
  positivity

theorem common_log (h : 0 < Λ) (p : 0 < d)
    (z : (d:ℂ)^2 * (Λ⁻¹ • mat W.op).det = 1) :
    common volume W T.t (T.δ/T.t) =
      commonUnit l M τ Λ T * d * Real.exp (-(heat τ T.t * distance l M U R)) := by
  rw [common,stationaryFactor,scaled_det W h p z,normalized_kernel,commonUnit]
  ring

theorem common_weight (hb : 0 < β) (step : β*T.t^2 = (l.val:ℝ))
    (h : 0 < Λ) {v w : ℂ}
    (price : ∃ d : ℝ, 0 < d ∧ Complex.exp v = (d:ℂ) ∧
      (d:ℂ)^2 * (Λ⁻¹ • mat W.op).det = 1)
    (head : J U = c * Complex.exp (-(A U:ℂ) + w)) :
    (common volume W T.t (T.δ/T.t):ℂ) * J U =
      (commonUnit l M τ Λ T:ℂ) * c * Complex.exp (-(charge l M β τ A R U:ℂ)) *
        Complex.exp (v+w) := by
  obtain ⟨d,p,e,z⟩ := price
  have q := T.tp
  have y : charge l M β τ A R U = A U + heat τ T.t * distance l M U R := by
    unfold charge heat
    rw [← step,_root_.mul_inv_rev]
    field_simp
  rw [common_log T W h p z,head,y,Complex.exp_add v,e,Complex.ofReal_mul,
    Complex.ofReal_mul,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_add,neg_add,
    Complex.exp_add,Complex.exp_add]
  ring

end
end YMCS.Torus.Vacuum.Slice.Continuation
