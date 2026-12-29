import JetSums
/-! Composition with a uniformly controlled analytic function on the
target space. Only two orders of the input at zero are used. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Pointwise
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : E → F} {I : Type} {v : I → E} {d : Prop} {U V : ℝ}

variable {H : F → G}

lemma chain (a : ContDiffAt ℝ ω f 0) (b : ContDiffAt ℝ ω H (f 0)) (u : E) :
    slope (H ∘ f) u =ᶠ[𝓝 0] fun x => fderiv ℝ H (f x) (slope f u x) := by
  filter_upwards [a.eventually (by simp),a.continuousAt.tendsto.eventually
    (b.eventually (by simp))] with x h k
  exact DFunLike.congr_fun (fderiv_comp x (k.differentiableAt (by simp))
    (h.differentiableAt (by simp))) u

lemma chain_two (a : ContDiffAt ℝ ω f 0) (b : ContDiffAt ℝ ω H (f 0)) (u w : E) :
    slope (slope (H ∘ f) w) u 0 =
      fderiv ℝ H (f 0) (slope (slope f w) u 0) +
      fderiv ℝ (fderiv ℝ H) (f 0) (slope f u 0) (slope f w 0) := by
  rw [(same (chain a b w) u).self_of_nhds]
  have l := ((b.fderiv_right (m := ω) (by simp)).differentiableAt
    (by simp)).hasFDerivAt.comp 0 (a.differentiableAt (by simp)).hasFDerivAt
  exact DFunLike.congr_fun (l.clm_apply
    ((analytic_slope a w).differentiableAt (by simp)).hasFDerivAt).fderiv u

def chainPrice (U : ℝ) := 1 + 4*U + 16*U*U

theorem Jets.compose (a : Jets d v f U) (z : f 0 = 0)
    (b : ContDiffAt ℝ ω H 0) (h : ‖H 0‖ ≤ V)
    (k : ‖fderiv ℝ H 0‖ ≤ 4*V) (m : ‖fderiv ℝ (fderiv ℝ H) 0‖ ≤ 16*V) :
    Jets d v (H ∘ f) (chainPrice U * V) := by
  have u := a.nonneg
  have r := (norm_nonneg _).trans h
  have g : ContDiffAt ℝ ω H (f 0) := z.symm ▸ b
  have aux (x : F) (t : ‖x‖ ≤ U) :
      ‖fderiv ℝ H 0 x‖ ≤ 4*V*U :=
    ((fderiv ℝ H 0).le_opNorm _).trans (mul_le_mul k t (norm_nonneg _) (by positivity))
  refine ⟨g.comp _ a.reg,?_,fun i => ?_,fun e i j => ?_⟩
  · rw [Function.comp_apply,z]
    exact h.trans (le_mul_of_one_le_left r (by unfold chainPrice; nlinarith))
  · rw [(chain a.reg g _).self_of_nhds]
    dsimp only
    rw [z]
    exact (aux _ (a.one i)).trans (by
      unfold chainPrice; nlinarith [show 0 ≤ 16*U*U*V by positivity])
  rw [chain_two a.reg g,z]
  let T := fderiv ℝ (fderiv ℝ H) 0
  have l : ‖T (slope f (v i) 0)‖ ≤ 16*V*U :=
    (T.le_opNorm _).trans (mul_le_mul m (a.one i) (norm_nonneg _) (by positivity))
  exact (norm_add_le _ _).trans ((add_le_add (aux _ (a.two e i j))
    (((T _).le_opNorm _).trans (mul_le_mul l (a.one j) (norm_nonneg _) (by positivity)))).trans
      (by unfold chainPrice; linarith))

end YMCS.Pointwise
end
