import CenterIncome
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
include j hu p a f₀ h₀ ev₀ pr room e pp small hb step

theorem physical_source (v : Propagation.Box (atSource S T Y)) :
    Complex.exp (evaluateSource (j.family V d (scaleHigh S) ρ G) T.t u (atSource S T Y) hu v) =
      varying (F := normalizedAction β A) (V := outputLink s d u)
        (U := E.center (outputLink s d u)) (τ := τ) W₀ J T.t Y := by
  have k := j.eval_income u hu p a pr room S T Y W₀ ev₀ h₀ f₀ e v
  have q₀ := j.center_income u hu p a pr room S W₀ ev₀ h₀ f₀ e
  have c₀ := cubic_read (F := j.classic V d (scaleHigh S)) u (atSource S T Y) hu v
    (z := scaleHigh S) W₀ (fun x hx => j.classic_read u x hu hx p a f₀ h₀ _ ev₀ hb)
  have b₀ := volume_eval u (atSource S T Y) hu v h₀ _ ev₀ pp (positive_high S) small
  have e₀ := source_jump S T Y (R := outputLink s d u) (U := E.center (outputLink s d u))
    (A := A) (τ := τ) (β := β) W₀
  rw [e₀] at c₀ b₀
  rw [family,source_eval u _ hu v,c₀,← add_assoc,Complex.exp_add,b₀,center_sub u _ hu v]
  exact source_ratio S T Y W₀ hb step e.1 _ _ k q₀
end Realization

end
end YMCS.Torus.Vacuum.Slice.Continuation
