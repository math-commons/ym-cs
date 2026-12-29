import OneNormalization
import CenterTransfer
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

open Comparison
open ScoreRows.Propagation.Assembly.Moving

structure Ledger where
  ρ : ℝ
  pos : 0 < ρ
  r : ℝ
  rate : 0 < r
  K : ℝ
  nn : 0 ≤ K

def HasLog (w : Ledger) (A : Field M → ℝ) (J : Laws M) :=
  LogDisk w.rate.le w.K w.ρ A J

structure Room (P : MatrixAllowance l r m H s) (w : Ledger) (S : Scale l m H)
    (d δ : ℝ) : Prop where
  fits : HighFits P d (scaleHigh S) δ
  transfer : s.b*δ ≤ w.ρ
  jac : scaleHigh S * P.rootFee ≤ 1/4
  rate : S.r ≤ min P.α w.r * (1/l.val)

variable {w : Ledger} {S : Scale l m H} (R : Room P w S d δ)
include R

lemma Room.low : S.r ≤ min P.α w.r :=
  R.rate.trans (mul_le_of_le_one_right (le_min P.ha.le w.rate.le)
    ((div_le_one (by positivity)).mpr (by exact_mod_cast l.property)))

def Room.next (R : Room P w S d δ) (p : 0 < t) : Ledger where
  ρ := halfWidth s*d
  pos := mul_pos (width_pos s p) R.fits.1
  r := S.r
  rate := S.disk.data.pos
  K := logAllowance l P.α P.L P.ratio + transferFee l (min P.α w.r) w.K + 1
  nn := by
    have b := P.lp
    have c := P.ratio_pos
    have u := sub_pos.mpr P.ratio_lt
    have v := w.nn
    unfold logAllowance diskCost transferFee
    positivity

end
end YMCS.Torus.Vacuum.Slice.Continuation
