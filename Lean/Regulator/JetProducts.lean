import JetSums
/-! Product rule with the four possible placements of two labeled
derivatives, including repeated directions. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Pointwise
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : E → F} {I : Type} {v : I → E} {d : Prop} {U V : ℝ}

variable {f g : E → ℝ}

lemma product (a : ContDiffAt ℝ ω f 0) (b : ContDiffAt ℝ ω g 0) (u : E) :
    slope (fun x => f x * g x) u =ᶠ[𝓝 0] fun x =>
      f x * slope g u x + g x * slope f u x := by
  filter_upwards [a.eventually (by simp),b.eventually (by simp)] with x h k
  exact DFunLike.congr_fun (((h.differentiableAt (by simp)).hasFDerivAt.mul
    (k.differentiableAt (by simp)).hasFDerivAt).fderiv) u

lemma norm_price {x y : ℝ} (a : ‖x‖ ≤ U) (b : ‖y‖ ≤ V) : ‖x*y‖ ≤ U*V :=
  (norm_mul_le _ _).trans (mul_le_mul a b (norm_nonneg _) ((norm_nonneg _).trans a))

theorem Jets.mul (a : Jets d v f U) (b : Jets d v g V) :
    Jets d v (fun x => f x * g x) (4*U*V) := by
  have p := mul_nonneg a.nonneg b.nonneg
  refine ⟨a.reg.mul b.reg,(norm_price a.value b.value).trans (by linarith),fun i => ?_,fun h i j => ?_⟩
  · rw [(product a.reg b.reg _).self_of_nhds]
    exact (norm_add_le _ _).trans ((add_le_add (norm_price a.value (b.one i))
      (norm_price b.value (a.one i))).trans (by linarith))
  · have r := analytic_slope a.reg (v j)
    have s := analytic_slope b.reg (v j)
    rw [(same (product a.reg b.reg _) _).self_of_nhds,
      (plus (a.reg.mul s) (b.reg.mul r) _).self_of_nhds]
    dsimp only
    rw [(product a.reg s _).self_of_nhds,(product b.reg r _).self_of_nhds]
    exact (norm_add_le _ _).trans ((add_le_add
      ((norm_add_le _ _).trans (add_le_add (norm_price a.value (b.two h i j))
        (norm_price (b.one j) (a.one i))))
      ((norm_add_le _ _).trans (add_le_add (norm_price b.value (a.two h i j))
        (norm_price (a.one j) (b.one i))))).trans_eq (by ring))

end YMCS.Pointwise
end
