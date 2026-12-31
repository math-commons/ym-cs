import ParityCommonSource
/-!
# Independence of the imaginary logarithm from the classical weight

The normalization at the origin fixes the logarithm before analytic
continuation on the unit ball.
-/
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.Degrees YMCS.SeriesGradient ScoreRows ScoreRows.Propagation
open Propagation.Assembly Propagation.Assembly.Moving
variable {l : ℕ+} {M : Shape} {β τ : ℝ} {A : Field (fine l M) → ℝ}
    {B : Branch l M β τ A} {m₁ H₁ ξ t z : ℝ} {s₂ : Scale l m₁ H₁}
    {x : Slot l M → ℝ} {k j : ℤ}
section
variable {G' : JointSource l M}

/-- Anchoring normalizes the logarithm itself at zero. -/
private lemma log_at_origin
    (a : TwoFields.Anchors s₂ (TwoFields.corners l M) ξ G') (b : ℝ) :
    val G' b 0 = 0 := by
  have eq : Sum.elim (0 : Slot l M → ℝ) (0 : AngleSlot M → ℝ) = 0 := by
    funext j
    cases j <;> rfl
  unfold val
  apply sum_eq_zero
  intro i _
  rw [eq,eval_eq _ _ zero_box,read_zero,a.starts i 0 (by simp [TwoFields.high,deg,slots]),
    mul_zero]

/-- Varying the classical prefactor changes only the real part of the
logarithm throughout the open unit ball at zero low field. Fix the branch
at the origin before continuing, so there is no ambiguity modulo 2π. -/
theorem Common.log_im
    (h : Common B t z k j G') (a : TwoFields.Anchors s₂ (TwoFields.corners l M) ξ G')
    (b : ℝ) (hx : ‖x‖ < 1) :
    (val G' b x).im = (val G' 0 x).im := by
  obtain ⟨_,_,_,_,_,_,e,_⟩ := h
  let f := fun y => weight G' b y + val G' 0 y
  have hf (y) (hy : ‖y‖ < 1) : ContDiffAt ℝ ω f y :=
    (Germ.cx (Germ.real ((analytic G' b hy).sub (analytic G' 0 hy)))).add
      (analytic G' 0 hy)
  have hz : f 0 = 0 := by simp [f,weight,log_at_origin a]
  have h₀ : ‖(0 : Slot l M → ℝ)‖ < 1 := by simp
  have g : ∀ᶠ y in 𝓝 0, f y = val G' b y := by
    have small : ∀ᶠ y in 𝓝 0, ‖f y‖ < 1 :=
      (hf 0 h₀).continuousAt.norm.eventually (gt_mem_nhds (by simp [hz]))
    have near : ∀ᶠ y in 𝓝 0, ‖val G' b y‖ < 1 :=
      (analytic G' b h₀).continuousAt.norm.eventually (gt_mem_nhds (by simp [log_at_origin a]))
    filter_upwards [small,near,e b] with y u v w
    change Complex.exp (f y) = Complex.exp (val G' b y) at w
    have d := YMCS.RootSplit.branch u.le v.le
    rw [Complex.exp_sub,w,div_self (Complex.exp_ne_zero _),Complex.log_one] at d
    exact sub_eq_zero.mp d.symm
  have r := continue_real (u := f) (v := val G' b) one_pos hf
    (fun _ hy => analytic G' b hy) g hx
  rw [← r]
  simp [f,weight]

/-- Axial reversal removes all terms below degree two in the regular part. -/
theorem Common.no_linear
    (h : Common B t z k j G') (a : TwoFields.Anchors s₂ (TwoFields.corners l M) ξ G') :
    fromDegree 2 (regular (cut G')) = regular (cut G') := by
  obtain ⟨_,_,_,_,_,rev,_⟩ := h
  exact remove (restriction a) rev

end
#print axioms Common.log_im
#print axioms Common.no_linear

end YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
