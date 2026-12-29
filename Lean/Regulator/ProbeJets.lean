import ProbeCauchy
/-! Control at the origin in a prescribed family of directions.
The last clause can be switched off when estimating only cubic terms. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Pointwise
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : E → F} {I : Type} {v : I → E} {d : Prop} {U V : ℝ}

def slope (f : E → F) (v : E) (x : E) := fderiv ℝ f x v

lemma same (h : f =ᶠ[𝓝 0] g) (a : E) : slope f a =ᶠ[𝓝 0] slope g a := by
  filter_upwards [h.eventuallyEq_nhds] with x hx
  rw [slope,slope,hx.fderiv_eq]

lemma analytic_slope {x : E} (h : ContDiffAt ℝ ω f x) (a : E) :
    ContDiffAt ℝ ω (slope f a) x :=
  (ContinuousLinearMap.apply ℝ F a).contDiff.contDiffAt.comp _ (h.fderiv_right (by simp))

lemma second (h : ContDiffAt ℝ ω f 0) (a b : E) :
    slope (slope f b) a 0 = fderiv ℝ (fderiv ℝ f) 0 a b :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ F b).hasFDerivAt.comp 0
    ((h.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)).hasFDerivAt).fderiv a

structure Jets (d : Prop) (v : I → E) (f : E → F) (U : ℝ) : Prop where
  reg : ContDiffAt ℝ ω f 0
  value : ‖f 0‖ ≤ U
  one : ∀ i, ‖slope f (v i) 0‖ ≤ U
  two : d → ∀ i j, ‖slope (slope f (v j)) (v i) 0‖ ≤ U

namespace Jets
lemma nonneg (a : Jets d v f U) : 0 ≤ U := (norm_nonneg _).trans a.value

theorem mono (a : Jets d v f U) (h : U ≤ V) : Jets d v f V :=
  ⟨a.reg,a.value.trans h,fun i => (a.one i).trans h,fun e i j => (a.two e i j).trans h⟩

lemma restrict (a : Jets d v f U) {q : Prop} (h : q → d) : Jets q v f U :=
  ⟨a.reg,a.value,a.one,fun e => a.two (h e)⟩

lemma congr (a : Jets d v f U) (e : g =ᶠ[𝓝 0] f) : Jets d v g U := by
  refine ⟨a.reg.congr_of_eventuallyEq e,?_,fun i => ?_,fun h i j => ?_⟩
  · rw [e.self_of_nhds]; exact a.value
  · rw [(same e _).self_of_nhds]; exact a.one _
  · rw [(same (same e _) _).self_of_nhds]; exact a.two h _ _

theorem zero : Jets d v (fun _ => (0:F)) 0 := by
  have z (a : E) : slope (fun _ => (0:F)) a = fun _ => 0 := by ext; simp [slope]
  exact ⟨contDiffAt_const,le_of_eq (norm_zero),by simp [z],by simp [z]⟩
end Jets

end YMCS.Pointwise
end
