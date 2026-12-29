import VerticalScore
import Whitened
import QuadraticFrames
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Filter Topology Set
open scoped ContDiff
namespace YMCS.Stationary
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

open HighForm

def hessian (f : E × F → ℝ) (p : E × F) : F →ₗ[ℝ] F :=
  (InnerProductSpace.toDual ℝ F).symm.toLinearEquiv.toLinearMap.comp (block f p).toLinearMap

lemma pairing (f : E × F → ℝ) (p : E × F) (x y : F) :
    inner ℝ (hessian f p x) y = block f p x y :=
  InnerProductSpace.toDual_symm_apply

lemma symmetric {f : E × F → ℝ} {p : E × F} (h : ContDiffAt ℝ ω f p) :
    (hessian f p).IsSymmetric := by
  intro x y
  rw [real_inner_comm (y := x),pairing,pairing,← vertical h]
  exact (fiber h).isSymmSndFDerivAt_of_omega _ _

lemma second {f : E × F → ℝ} {a : E} (h : ContDiffAt ℝ ω f (a,0))
    (z : score f (a,0) = 0) :
    Second (fun v => f (a,v)) (hessian f (a,0)) := by
  intro v
  rw [pairing,← vertical h]
  exact ray (fiber h) z v

omit [FiniteDimensional ℝ F] in
lemma op_bound (H : F →L[ℝ] F →L[ℝ] ℝ) (v : F) : |H v v| ≤ ‖H‖ * ‖v‖^2 := by
  rw [← Real.norm_eq_abs,pow_two,← mul_assoc]
  exact ((H v).le_opNorm v).trans (mul_le_mul_of_nonneg_right (H.le_opNorm v) (norm_nonneg _))

omit [FiniteDimensional ℝ F] in
lemma price {H G : F →L[ℝ] F →L[ℝ] ℝ} {m K : ℝ}
    (h : ∀ v, m * ‖v‖^2 ≤ G v v ∧ G v v ≤ K * ‖v‖^2)
    (close : ‖H-G‖ ≤ m/2) (v : F) :
    m/2 * ‖v‖^2 ≤ H v v ∧ H v v ≤ (K+m/2) * ‖v‖^2 := by
  have e := (op_bound (H-G) v).trans (mul_le_mul_of_nonneg_right close (sq_nonneg _))
  simp only [sub_apply,abs_le] at e
  constructor <;> linarith [(h v).1,(h v).2]

omit [FiniteDimensional ℝ F] in
lemma regular_block {f : E × F → ℝ} {p : E × F} (h : ContDiffAt ℝ ω f p) :
    ContDiffAt ℝ ω (block f) p :=
  ((regular_score h).fderiv_right (m := ω) (by simp)).clm_comp contDiffAt_const

/-- A single neighborhood for all directions. Its size may still
depend on f. The two output constants only depend on m and K. -/
theorem stable {f : E × F → ℝ} {m K : ℝ} (hm : 0 < m) (h : ContDiffAt ℝ ω f 0)
    (z : ∀ᶠ a in 𝓝 (0:E), score f (a,0) = 0)
    (b : ∀ v, m * ‖v‖^2 ≤ block f 0 v v ∧ block f 0 v v ≤ K * ‖v‖^2) :
    ∀ᶠ a in 𝓝 (0:E), (hessian f (a,0)).IsSymmetric ∧ Positive (hessian f (a,0)) ∧
      Second (fun v => f (a,v)) (hessian f (a,0)) ∧
      ∀ v, m/2 * ‖v‖^2 ≤ block f (a,0) v v ∧ block f (a,0) v v ≤ (K+m/2) * ‖v‖^2 := by
  have q : Tendsto (fun a : E => (a,(0:F))) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds tendsto_const_nhds
  have t := (regular_block h).continuousAt.tendsto.comp q
  filter_upwards [z,q.eventually (h.eventually (by simp)),
    t.eventually (Metric.ball_mem_nhds _ (half_pos hm))] with a za ha k
  rw [dist_eq_norm] at k
  have lo := price b k.le
  refine ⟨symmetric ha,?_,second ha za,lo⟩
  intro v hv
  rw [pairing]
  exact lt_of_lt_of_le (mul_pos (half_pos hm) (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv))) (lo v).1

end
end YMCS.Stationary
