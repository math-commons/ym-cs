import JetLinear
/-! Directional derivatives through order four. The order matches the
ordered Taylor tensors, without factorials. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Variation
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f g : E → F} {H : F → G}

abbrev D₁ (f : E → F) := fderiv ℝ f
abbrev D₂ (f : E → F) := D₁ (D₁ f)
abbrev D₃ (f : E → F) := D₁ (D₂ f)
abbrev D₄ (f : E → F) := D₁ (D₃ f)

lemma reg (h : ContDiffAt ℝ ω f x) : ContDiffAt ℝ ω (D₁ f) x := h.fderiv_right (by simp)
lemma der (h : ContDiffAt ℝ ω f x) : HasFDerivAt f (D₁ f x) x :=
  (h.differentiableAt (by simp)).hasFDerivAt

lemma same₁ (h : f =ᶠ[𝓝 x] g) : D₁ f =ᶠ[𝓝 x] D₁ g := by
  filter_upwards [h.eventuallyEq_nhds] with z k
  exact k.fderiv_eq

lemma same₂ (h : f =ᶠ[𝓝 x] g) : D₂ f =ᶠ[𝓝 x] D₂ g := same₁ (same₁ h)
lemma same₃ (h : f =ᶠ[𝓝 x] g) : D₃ f =ᶠ[𝓝 x] D₃ g := same₁ (same₂ h)

lemma first_apply {u : E → F →L[ℝ] G} (a : ContDiffAt ℝ ω u x) (b : ContDiffAt ℝ ω f x) (v : E) :
    D₁ (fun z => u z (f z)) x v = u x (D₁ f x v) + D₁ u x v (f x) :=
  DFunLike.congr_fun ((der a).clm_apply (der b)).fderiv v

lemma fixed₁ {u : E → F →L[ℝ] G} (h : ContDiffAt ℝ ω u x) (v : F) (a : E) :
    D₁ (fun z => u z v) x a = D₁ u x a v :=
  DFunLike.congr_fun ((ContinuousLinearMap.apply ℝ G v).hasFDerivAt.comp x (der h)).fderiv a

lemma read₁ (h : ContDiffAt ℝ ω f x) (u a : E) :
    D₁ (fun z => D₁ f z u) x a = D₂ f x a u := fixed₁ (reg h) u a

lemma linear₂ (L : F →L[ℝ] G) (h : ContDiffAt ℝ ω f x) (a b : E) :
    D₂ (L ∘ f) x a b = L (D₂ f x a b) := by
  have m : iteratedFDeriv ℝ 2 (L ∘ f) x ![a,b] = L (iteratedFDeriv ℝ 2 f x ![a,b]) :=
    DFunLike.congr_fun (L.iteratedFDeriv_comp_left
    (h.of_le (by simp : (2 : WithTop ℕ∞) ≤ ω)) le_rfl) ![a,b]
  simp only [iteratedFDeriv_succ_apply_right] at m
  exact m

lemma linear₃ (L : F →L[ℝ] G) (h : ContDiffAt ℝ ω f x) (a b c : E) :
    D₃ (L ∘ f) x a b c = L (D₃ f x a b c) := by
  have m : iteratedFDeriv ℝ 3 (L ∘ f) x ![a,b,c] = L (iteratedFDeriv ℝ 3 f x ![a,b,c]) :=
    DFunLike.congr_fun (L.iteratedFDeriv_comp_left
    (h.of_le (by simp : (3 : WithTop ℕ∞) ≤ ω)) le_rfl) ![a,b,c]
  simp only [iteratedFDeriv_succ_apply_right] at m
  exact m

lemma read₂ (h : ContDiffAt ℝ ω f x) (u a b : E) :
    D₂ (fun z => D₁ f z u) x a b = D₃ f x a b u :=
  linear₂ (ContinuousLinearMap.apply ℝ F u) (reg h) a b

lemma read₃ (h : ContDiffAt ℝ ω f x) (u a b c : E) :
    D₃ (fun z => D₁ f z u) x a b c = D₄ f x a b c u :=
  linear₃ (ContinuousLinearMap.apply ℝ F u) (reg h) a b c

end YMCS.Variation
end
