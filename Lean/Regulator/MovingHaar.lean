import AnalyticSinc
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


open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

variable {I : Type} [NormedAddCommGroup I] [NormedSpace ℝ I] {p : I}
variable {f : I → AngleSlot M → ℝ} {g : I → Slot l M → ℝ}
  {J : Field (fine l M) → ℂ}


def restoreHigh (z ε : ℝ) (x : Slot l M → ℝ) :=
  Real.exp (‖(z/ε) • vector x‖ ^ 2 / 2)

theorem restore_at (a : ContDiffAt ℝ ω g p) :
    ContDiffAt ℝ ω (fun i => restoreHigh z ε (g i)) p := by
  have e : ContDiffAt ℝ ω (fun i => (z/ε) • vector (g i)) p :=
    (contDiffAt_const (c := z/ε)).smul (vector_at a)
  exact ((e.norm_sq ℝ).div_const _).exp

theorem restore_exact (a : 0 < z) (b : 0 < ε) (X : Modes l M) :
    restoreHigh z ε (highArgument z ε X) = restoreGaussian X := by
  change Real.exp (‖(z/ε) • ((ε/z) • (WithLp.toLp 2 X : Space2 l M))‖ ^ 2 / 2) = _
  rw [smul_smul,show z/ε*(ε/z) = 1 by field_simp,one_smul]
  rfl

theorem haar_at (gate : Gate t) (a : ContDiffAt ℝ ω f p)
    (b : ContDiffAt ℝ ω g p) (h : ‖f p‖ < 1) :
    ContDiffAt ℝ ω (fun i => haarSin (readHigh V t z (f i) (g i))) p := by
  have c := (gate.inside h.le).trans_lt h
  have w := (gate.regular h).comp p a
  have k : ContDiffAt ℝ ω (fun i => readHigh V t z (f i) (g i)) p := by
    apply vector_at
    apply contDiffAt_pi.mpr
    intro i
    refine contDiffAt_const.mul (ContDiffAt.sum fun j _ => ?_)
    exact (Germ.real ((analytic_eval (V i j) c).comp p w)).mul (contDiffAt_pi.mp b j)
  exact real_product fun i => regular_sinc ((contDiffAt_piLp 2).mp k i)

end
end YMCS.Torus.Vacuum.Slice.Continuation
