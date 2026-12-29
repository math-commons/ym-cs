import ReducedBlocks
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Ring.Units
/-! The selected center enters the second derivative of a minimum
through a single mixed column of the high inverse. -/
set_option autoImplicit false
open Filter Topology
open scoped ContDiff
noncomputable section
namespace YMCS.Stationary
namespace Reduced
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    {J : E × F → ℝ} {z : E × F}

def green (J : E × F → ℝ) (z : E × F) := Ring.inverse (high J z)

def schurEntry (J : E × F → ℝ) (z : E × F) (e c : E) :=
  low J z e c - inner ℝ (cross J z e) (green J z (cross J z c))

lemma regular_high (a : ContDiffAt ℝ ω J z) :
    ContDiffAt ℝ ω (high J) z := by
  exact (smooth a).analyticAt.fderiv.contDiffAt.clm_comp contDiffAt_const

lemma invertible_near (a : ContDiffAt ℝ ω J z) (b : IsUnit (high J z)) :
    ∀ᶠ p in 𝓝 z, IsUnit (high J p) :=
  (regular_high a).continuousAt.tendsto.eventually (Units.isOpen.eventually_mem b)

lemma solve_of_unit (a : IsUnit (high J z)) {x v : F} (h : high J z x = v) :
    green J z v = x := by
  rw [green,← h,← mul_apply_eq_comp,Ring.inverse_mul_cancel _ a]; rfl

lemma derivative_of_stationary (a : IsUnit (high J z)) (c : E) (x : F)
    (w : fderiv ℝ (gradient J) z (c,x) = 0) :
    x = -(green J z (cross J z c)) := by
  apply neg_eq_iff_eq_neg.mp
  symm
  apply solve_of_unit a
  change fderiv ℝ (gradient J) z (0,-x) = _
  rw [show ((0:E),-x) = (c,0)-(c,x) by simp [Prod.mk_sub_mk],map_sub,w,sub_zero]
  rfl

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
variable {L : D →L[ℝ] E} {s : D → F} {u : D}

def graph (L : D →L[ℝ] E) (s : D → F) (u : D) := (L u, s u)

omit [FiniteDimensional ℝ F] in
lemma graph_deriv (L : D →L[ℝ] E) (hs : DifferentiableAt ℝ s u) :
    HasFDerivAt (graph L s) (L.prod (fderiv ℝ s u)) u :=
  L.hasFDerivAt.prodMk hs.hasFDerivAt

omit [FiniteDimensional ℝ F] in
lemma envelope (a : ContDiffAt ℝ ω J (graph L s u)) (hs : DifferentiableAt ℝ s u)
    (stat : score J (graph L s u) = 0) (e : D) :
    fderiv ℝ (J ∘ graph L s) u e = probe J (L e) (graph L s u) := by
  have d := (a.differentiableAt (by simp)).hasFDerivAt
  rw [(d.comp u (graph_deriv L hs)).fderiv]
  change fderiv ℝ J (graph L s u) (L e,fderiv ℝ s u e) = _
  rw [show (L e,fderiv ℝ s u e) = (L e,0) + (0,fderiv ℝ s u e) by simp [Prod.mk_add_mk],
    map_add,← eval_score d.differentiableAt,stat]
  exact add_zero _

lemma center_deriv (a : ContDiffAt ℝ ω J (graph L s u)) (hs : DifferentiableAt ℝ s u)
    (stat : ∀ᶠ v in 𝓝 u, score J (graph L s v) = 0)
    (inv : IsUnit (high J (graph L s u))) (c : D) :
    fderiv ℝ s u c = -(green J (graph L s u) (cross J (graph L s u) (L c))) := by
  apply derivative_of_stationary inv
  have eq : gradient J ∘ graph L s =ᶠ[𝓝 u] fun _ => 0 := by
    filter_upwards [stat] with v hv
    simp [gradient,hv]
  have d := (((smooth a).differentiableAt (by simp)).hasFDerivAt.comp u (graph_deriv L hs)).fderiv
  rw [eq.fderiv_eq,fderiv_const_apply] at d
  exact DFunLike.congr_fun d.symm c

theorem formula (a : ContDiffAt ℝ ω J (graph L s u)) (hs : DifferentiableAt ℝ s u)
    (stat : ∀ᶠ v in 𝓝 u, score J (graph L s v) = 0)
    (inv : IsUnit (high J (graph L s u))) (e c : D) :
    fderiv ℝ (probe J (L e) ∘ graph L s) u c =
      schurEntry J (graph L s u) (L e) (L c) := by
  have b : DifferentiableAt ℝ (probe J (L e)) (graph L s u) :=
    (ContinuousLinearMap.apply ℝ ℝ (L e,(0:F))).differentiableAt.comp _
      a.analyticAt.fderiv.differentiableAt
  rw [(b.hasFDerivAt.comp u (graph_deriv L hs)).fderiv]
  change fderiv ℝ (probe J (L e)) (graph L s u) (L c,fderiv ℝ s u c) = _
  rw [slope a,center_deriv a hs stat inv,inner_neg_right,← sub_eq_add_neg]
  rfl

end Reduced
end YMCS.Stationary
