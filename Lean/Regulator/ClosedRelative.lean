import ClosedSource
import CommonRate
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

open MeasureTheory YMCS.Occurrence YMCS.OutputRow YMCS.Vertices
open TwoFields.Coarse
variable [LinearOrder (Free l M)]

def mixIntegral (S : Scale l m₁ H₁) (T : Parameters) (F₀ : TwoFields.Source l M (AngleSlot M))
    (u : AngleSlot M → ℝ) (hu : Propagation.Box u) :=
  YMCS.Occurrence.actual (weighted S (TwoFields.corners l M) F₀) T volume univ
    (YMCS.TaylorLog.decorate TwoFields.external (Conversion.coord (unitPoint u hu))
      (multiplier S (TwoFields.corners l M)))

namespace Realization
include j p a f₀ h₀ ev₀ pr room e pp small hb step
theorem relative_eq
    (b₀ : TwoFields.Anchors S (TwoFields.corners l M) K (j.family V d (scaleHigh S) ρ G))
    (t₀ : TwoFields.Coarse.Ready S K T) :
    relative volume (A := normalizedAction β A) (V := outputLink s d u)
        (U := E.center (outputLink s d u)) (τ := τ) W₀ T.t (T.δ/T.t) J =
      mixIntegral S T (j.family V d (scaleHigh S) ρ G) u hu := by
  apply integral_congr_ae
  filter_upwards [product_ae (l := l) (M := M) volume (div_pos (T.tp.trans_le T.td) T.tp)]
    with Y hY
  have hv := atSource_small S T Y hY t₀.toTuning
  refine (j.physical_source u hu p a pr room S T Y W₀ ev₀ h₀ f₀ pp small hb step e hv).symm.trans ?_
  exact congrArg Complex.exp ((TwoFields.full_exponent S _ _ b₀ t₀.toTuning
    (Conversion.coord (unitPoint u hu)) (fun _ => (unitPoint u hu).le _) Y hY).symm.trans
      (unchanged S _ _ T Y _ univ).symm)
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
