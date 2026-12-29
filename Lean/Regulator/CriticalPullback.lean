import StableHessian

open Filter Topology
open scoped ContDiff
namespace YMCS.Stationary
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {f : E → ℝ} {g : E → E} (hf : ContDiffAt ℝ ω f (g 0))
  (hg : ContDiffAt ℝ ω g 0) (z : fderiv ℝ f (g 0) = 0)

include hf hg z in
lemma composed_zero : fderiv ℝ (f ∘ g) 0 = 0 := by
  rw [fderiv_comp _ (hf.differentiableAt (by simp)) (hg.differentiableAt (by simp)),z]
  rfl

include hf hg z in
theorem pullback (x y : E) :
    fderiv ℝ (fderiv ℝ (f ∘ g)) 0 x y =
      fderiv ℝ (fderiv ℝ f) (g 0) (fderiv ℝ g 0 x) (fderiv ℝ g 0 y) := by
  have a := ((hf.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have b := ((hg.fderiv_right (m := ω) (by simp)).differentiableAt (by simp)).hasFDerivAt
  have c := (a.comp 0 (hg.differentiableAt (by simp)).hasFDerivAt).clm_comp b
  have q : fderiv ℝ (f ∘ g) =ᶠ[𝓝 0] fun x =>
      (fderiv ℝ f (g x)).comp (fderiv ℝ g x) := by
    filter_upwards [hg.continuousAt.tendsto.eventually (hf.eventually (by simp)),
      hg.eventually (by simp)] with p u v
    exact fderiv_comp p (u.differentiableAt (by simp)) (v.differentiableAt (by simp))
  rw [(c.congr_of_eventuallyEq q).fderiv]
  simp [z]

open HighForm
include hf hg z in
theorem pulled_second {A B : E →ₗ[ℝ] E}
    (a : ∀ x y, inner ℝ (A x) y = fderiv ℝ (fderiv ℝ f) (g 0) x y)
    (b : A.IsSymmetric) (d : B.IsSymmetric) {w : E → ℝ}
    (c : Second w B) (e : w =ᶠ[𝓝 0] (f ∘ g)) (x y : E) :
    inner ℝ (B x) y = inner ℝ (A (fderiv ℝ g 0 x)) (fderiv ℝ g 0 y) := by
  have h (u : E) : inner ℝ (B u) u = inner ℝ (A (fderiv ℝ g 0 u)) (fderiv ℝ g 0 u) := by
    rw [a,← pullback hf hg z]
    have t : Tendsto (fun s : ℝ => s • u) (𝓝[≠] 0) (𝓝 0) := by
      simpa using! (tendsto_nhdsWithin_of_tendsto_nhds
        (s := ({(0:ℝ)}ᶜ)) ((continuous_id.smul (continuous_const (y := u))).tendsto 0))
    refine tendsto_nhds_unique (c u) ((ray (hf.comp _ hg) (composed_zero hf hg z) u).congr' ?_)
    filter_upwards [t.eventually e] with t ht
    rw [ht,e.self_of_nhds]
  have p := h (x+y)
  rw [HighForm.expand d,map_add,HighForm.expand b,h x,h y] at p
  linarith

end
end YMCS.Stationary
