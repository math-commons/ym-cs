import OrderedVariation
/-! The first three derivatives of a composed scalar or vector map.
Application is written with the operator as the first factor. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Variation
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f g : E → F} {H : F → G}

lemma at_fixed (h : ContDiffAt ℝ ω f x) (v : E) :
    ContDiffAt ℝ ω (fun z => D₁ f z v) x :=
  (ContinuousLinearMap.apply ℝ F v).contDiff.contDiffAt.comp _ (reg h)

lemma apply₂ {u : E → F →L[ℝ] G} (a : ContDiffAt ℝ ω u x) (b : ContDiffAt ℝ ω f x) (v w : E) :
    D₂ (fun z => u z (f z)) x v w =
      u x (D₂ f x v w) + D₁ u x v (D₁ f x w) +
        (D₁ u x w (D₁ f x v) + D₂ u x v w (f x)) := by
  have h : (fun z => D₁ (fun y => u y (f y)) z w) =ᶠ[𝓝 x]
      fun z => u z (D₁ f z w) + D₁ u z w (f z) := by
    filter_upwards [a.eventually (by simp),b.eventually (by simp)] with z g k
    exact first_apply g k _
  have s := (der (a.clm_apply (at_fixed b w))).add (der ((at_fixed a w).clm_apply b))
  rw [← read₁ (a.clm_apply b) w v,(same₁ h).self_of_nhds]
  refine (DFunLike.congr_fun s.fderiv v).trans ?_
  rw [_root_.add_apply,first_apply a (at_fixed b w),first_apply (at_fixed a w) b,
    read₁ a,read₁ b]

lemma comp₁ (a : ContDiffAt ℝ ω f x) (b : ContDiffAt ℝ ω H (f x)) (v : E) :
    D₁ (H ∘ f) x v = D₁ H (f x) (D₁ f x v) :=
  DFunLike.congr_fun ((der b).comp x (der a)).fderiv v

lemma comp_along (a : ContDiffAt ℝ ω f x) (b : ContDiffAt ℝ ω H (f x)) (v : E) :
    (fun z => D₁ (H ∘ f) z v) =ᶠ[𝓝 x] fun z => (D₁ H ∘ f) z (D₁ f z v) := by
  filter_upwards [a.eventually (by simp),a.continuousAt.tendsto.eventually
    (b.eventually (by simp))] with z g k
  exact comp₁ g k _

lemma comp₂ (a : ContDiffAt ℝ ω f x) (b : ContDiffAt ℝ ω H (f x)) (v w : E) :
    D₂ (H ∘ f) x v w = D₁ H (f x) (D₂ f x v w) +
      D₂ H (f x) (D₁ f x v) (D₁ f x w) := by
  rw [← read₁ (b.comp x a) w v,(same₁ (comp_along a b w)).self_of_nhds,
    first_apply ((reg b).comp x a) (at_fixed a w),read₁ a,comp₁ a (reg b)]
  rfl

lemma comp₃ (a : ContDiffAt ℝ ω f x) (b : ContDiffAt ℝ ω H (f x)) (u v w : E) :
    D₃ (H ∘ f) x u v w = D₁ H (f x) (D₃ f x u v w) +
      D₂ H (f x) (D₁ f x u) (D₂ f x v w) +
      (D₂ H (f x) (D₁ f x v) (D₂ f x u w) +
        (D₂ H (f x) (D₂ f x u v) (D₁ f x w) +
         D₃ H (f x) (D₁ f x u) (D₁ f x v) (D₁ f x w))) := by
  rw [← read₂ (b.comp x a) w u v,(same₂ (comp_along a b w)).self_of_nhds,
    apply₂ ((reg b).comp x a) (at_fixed a w),read₂ a,read₁ a,read₁ a,
    comp₁ a (reg b),comp₁ a (reg b),comp₂ a (reg b),_root_.add_apply]
  rfl

end YMCS.Variation
end
