import VariationChain
/-! Ordered Leibniz rule for a moving vector and covector. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Variation
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f g : E → F} {H : F → G}

lemma add₂ (a : ContDiffAt ℝ ω f x) (b : ContDiffAt ℝ ω g x) (v w : E) :
    D₂ (fun y => f y + g y) x v w = D₂ f x v w + D₂ g x v w := by
  have t : iteratedFDeriv ℝ 2 (f + g) x ![v,w] =
      iteratedFDeriv ℝ 2 f x ![v,w] + iteratedFDeriv ℝ 2 g x ![v,w] := by
    rw [iteratedFDeriv_add_apply (a.of_le (by simp)) (b.of_le (by simp)),_root_.add_apply]
  simp only [iteratedFDeriv_succ_apply_right] at t
  exact t

lemma apply₃ {u : E → F →L[ℝ] G} (a : ContDiffAt ℝ ω u x) (b : ContDiffAt ℝ ω f x) (t v w : E) :
    D₃ (fun z => u z (f z)) x t v w =
      (u x (D₃ f x t v w) + D₁ u x t (D₂ f x v w) +
        (D₁ u x v (D₂ f x t w) + D₂ u x t v (D₁ f x w))) +
      (D₁ u x w (D₂ f x t v) + D₂ u x t w (D₁ f x v) +
        (D₂ u x v w (D₁ f x t) + D₃ u x t v w (f x))) := by
  have h : (fun z => D₁ (fun y => u y (f y)) z w) =ᶠ[𝓝 x]
      fun z => u z (D₁ f z w) + D₁ u z w (f z) := by
    filter_upwards [a.eventually (by simp),b.eventually (by simp)] with z g k
    exact first_apply g k _
  rw [← read₂ (a.clm_apply b) w t v,(same₂ h).self_of_nhds,
    add₂ (a.clm_apply (at_fixed b w)) ((at_fixed a w).clm_apply b),
    apply₂ a (at_fixed b w),apply₂ (at_fixed a w) b,read₁ a,read₁ a,
    read₁ b,read₁ b,read₂ a,read₂ b]

end YMCS.Variation
end
