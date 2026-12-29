import JetChain
/-! Linear readout of probe jets, including the sup norm on a changing
number of input coordinates. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Pointwise
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : E → F} {I : Type} {v : I → E} {d : Prop} {U V : ℝ}

variable (L : F →L[ℝ] G)

lemma linear (a : ContDiffAt ℝ ω f 0) (u : E) :
    slope (L ∘ f) u =ᶠ[𝓝 0] fun x => L (slope f u x) := by
  filter_upwards [a.eventually (by simp)] with x h
  exact DFunLike.congr_fun (L.hasFDerivAt.comp x (h.differentiableAt (by simp)).hasFDerivAt).fderiv u

lemma linear_two (a : ContDiffAt ℝ ω f 0) (u w : E) :
    slope (slope (L ∘ f) w) u 0 = L (slope (slope f w) u 0) := by
  rw [(same (linear L a w) u).self_of_nhds]
  exact (linear L (analytic_slope a w) u).self_of_nhds

lemma Jets.map (a : Jets d v f U) (h : ∀ x, ‖L x‖ ≤ V*‖x‖) (k : 0 ≤ V) :
    Jets d v (L ∘ f) (V*U) := by
  refine ⟨L.contDiff.contDiffAt.comp _ a.reg,
    (h _).trans (mul_le_mul_of_nonneg_left a.value k),fun i => ?_,fun e i j => ?_⟩
  · rw [(linear L a.reg _).self_of_nhds]
    exact (h _).trans (mul_le_mul_of_nonneg_left (a.one i) k)
  · rw [linear_two L a.reg]
    exact (h _).trans (mul_le_mul_of_nonneg_left (a.two e i j) k)

lemma Jets.reflect (a : ContDiffAt ℝ ω f 0) (h : ∀ x, ‖L x‖ = ‖x‖) (k : Jets d v (L ∘ f) U) :
    Jets d v f U := by
  refine ⟨a,by rw [← h]; exact k.value,fun i => ?_,fun e i j => ?_⟩
  · rw [← h,← show slope (L ∘ f) (v i) 0 = L (slope f (v i) 0) from
      (linear L a _).self_of_nhds]
    exact k.one i
  · rw [← h,← linear_two L a]
    exact k.two e i j

lemma Jets.pi {J : Type} [Fintype J] {u : E → J → F}
    (a : ContDiffAt ℝ ω u 0) (k : 0 ≤ U)
    (h : ∀ j, Jets d v (fun x => u x j) U) : Jets d v u U := by
  refine ⟨a,(pi_norm_le_iff_of_nonneg k).mpr fun j => (h j).value,fun i =>
    (pi_norm_le_iff_of_nonneg k).mpr fun j => ?_,fun e i l =>
    (pi_norm_le_iff_of_nonneg k).mpr fun j => ?_⟩
  · let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => F) j
    simpa only [(linear P a (v i)).self_of_nhds] using!
      (show ‖slope (P ∘ u) (v i) 0‖ ≤ U from (h j).one i)
  · let P := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : J => F) j
    simpa only [linear_two P a] using!
      (show ‖slope (slope (P ∘ u) (v l)) (v i) 0‖ ≤ U from (h j).two e i l)

end YMCS.Pointwise
end
