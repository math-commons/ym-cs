import MovingUnits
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

theorem scalar_ratio {d e y b : ℝ} {v w r : ℂ} (f : c ≠ 0) :
    Complex.exp (((-(d-e) + y + b:ℝ):ℂ) + (v-w)) * r =
      (c * Complex.exp (-(d:ℂ) + v) / (c * Complex.exp (-(e:ℂ) + w))) *
        (Real.exp y:ℂ) * r * (Real.exp b:ℂ) := by
  rw [mul_div_mul_left _ _ f,← Complex.exp_sub,Complex.ofReal_exp,Complex.ofReal_exp,
    ← Complex.exp_add,mul_right_comm _ r,← Complex.exp_add]
  simp only [Complex.ofReal_add,Complex.ofReal_neg,Complex.ofReal_sub]
  ring_nf

theorem source_ratio (hb : 0 < β) (step : β*T.t^2 = (l.val:ℝ))
    (non : c ≠ 0) (v w : ℂ)
    (out : J (Comparison.displaced W T.t Y) =
      c * Complex.exp (-(A (Comparison.displaced W T.t Y):ℂ) + v))
    (head : J U = c * Complex.exp (-(A U:ℂ) + w)) :
    let L := Slice.bare l M τ (normalizedAction β A) R U
    let b := freeTerm (scaleHigh S) (atSource S T Y)
    Complex.exp ((((T.t^2:ℝ):ℂ))⁻¹ * ((-(L (offset W T.t Y) - L 0 - b):ℝ):ℂ) +
      (v-w)) * (haarSin (offset W T.t Y):ℂ) = varying W J T.t Y := by
  dsimp only
  rw [← Complex.ofReal_inv,← Complex.ofReal_mul,free_units S T Y W hb step]
  unfold varying
  dsimp only
  unfold Comparison.displaced at out
  rw [out,head]
  exact scalar_ratio non

end
end YMCS.Torus.Vacuum.Slice.Continuation
