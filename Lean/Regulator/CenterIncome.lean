import MovingRatio
import LawDisk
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

variable (pr : 0 < ρ) (room : s.b*δ ≤ ρ)
  {G : Dens (fine l M)} {μ ν : ℝ} {hn : 0 ≤ ν} {hm : 0 ≤ μ}
open ScoreRows.Propagation.Assembly.Moving
variable {m₁ H₁ ε : ℝ} (S : Scale l m₁ H₁)

open YMCS.Vertices Comparison
variable (T : Parameters) (Y : Modes l M)
  {U : Field (fine l M)} {R : Field M}
  (W : Form (Slice.bare l M τ (normalizedAction β A) R U))
  {J : Field (fine l M) → ℂ} {c : ℂ}

variable (W₀ : Form (leftAction E (atField (halfWidth s*d) u)))
  (ev₀ : YMCS.Jacobian.read (unitPoint u hu) V = mat (HighForm.root W₀.symm))
  (h₀ : YMCS.KernelRows.Rows (geo l M P.ha.le) V P.rootFee)
  (f₀ : HighFits P d (scaleHigh S) δ) (pp : 0 < P.rootFee)
  (small : scaleHigh S * P.rootFee ≤ 1/4) (hb : 0 < β)
  (step : β*T.t^2 = (l.val:ℝ))
  (e : income A J ρ c G)

namespace Realization
include j hu p a f₀ h₀ ev₀ pr room e

theorem center_income :
    J (E.center (outputLink s d u)) =
      c * Complex.exp (-(A (E.center (outputLink s d u)):ℂ) +
        YMCS.SeriesGradient.total (j.carried V d (scaleHigh S) ρ G) (glue u 0)) := by
  have q₀ := j.carry_value u 0 hu (fun _ => by simp) p a f₀ h₀ _ ev₀ pr room e
  dsimp only at q₀
  rw [jump_zero,show (0:Space2 l M).ofLp = 0 from rfl,Slice.still] at q₀
  exact q₀

theorem eval_income (v : Propagation.Box (atSource S T Y)) :
    J (Comparison.displaced (V := outputLink s d u) (U := E.center (outputLink s d u))
      (A := normalizedAction β A) (τ := τ) W₀ T.t Y) =
      c * Complex.exp (-(A (displace l M (E.center (outputLink s d u))
        (offset W₀ T.t Y).ofLp):ℂ) +
        YMCS.SeriesGradient.total (j.carried V d (scaleHigh S) ρ G) (glue u (atSource S T Y))) := by
  have q₀ := j.carry_value u _ hu v p a f₀ h₀ _ ev₀ pr room e
  dsimp only at q₀
  rw [source_jump S T Y (R := outputLink s d u) (U := E.center (outputLink s d u))
    (A := A) (τ := τ) (β := β) W₀] at q₀
  exact q₀
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
