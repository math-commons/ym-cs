import VariationChain
/-! A stationary section for a linear constraint. Freeze the tangent
of the section in the final input slot. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Variation
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f g : E → F} {H : F → G}

variable {J : F → ℝ} {P : F →L[ℝ] G} {L : E →L[ℝ] G}

structure Critical (J : F → ℝ) (f : E → F) (P : F →L[ℝ] G) (L : E →L[ℝ] G) : Prop where
  regular : ContDiffAt ℝ ω J 0
  smooth : ContDiffAt ℝ ω f 0
  base : f 0 = 0
  proj : P ∘ f = L
  stat : ∀ᶠ z in 𝓝 0, ∀ v, P v = 0 → D₁ J (f z) v = 0

namespace Critical
variable (h : Critical J f P L)
include h

lemma unfolded : ContDiffAt ℝ ω J (f 0) := by rw [h.base]; exact h.regular

lemma readout {z : E} (a : ContDiffAt ℝ ω f z) (u : E) :
    P (D₁ f z u) = L u := by
  have e := DFunLike.congr_fun (P.hasFDerivAt.comp z (der a)).fderiv u
  rw [h.proj,L.hasFDerivAt.fderiv] at e
  exact e.symm

lemma second_free (a b : E) : P (D₂ f 0 a b) = 0 := by
  rw [← linear₂ P h.smooth,h.proj,D₂,show D₁ (L : E → G) = fun _ => L from
    funext fun _ => L.hasFDerivAt.fderiv]
  simp [D₁]

lemma third_free (a b c : E) : P (D₃ f 0 a b c) = 0 := by
  rw [← linear₃ P h.smooth,h.proj,D₃,D₂,show D₁ (L : E → G) = fun _ => L from
    funext fun _ => L.hasFDerivAt.fderiv]
  simp [D₁]

lemma frozen (u : E) :
    (fun z => D₁ (J ∘ f) z u) =ᶠ[𝓝 0]
      (fun y => D₁ J y (D₁ f 0 u)) ∘ f := by
  filter_upwards [h.stat,comp_along h.smooth h.unfolded u,
    h.smooth.eventually (by simp)] with z s g t
  rw [g,Function.comp_apply,Function.comp_apply]
  exact sub_eq_zero.mp (by
    rw [← map_sub]
    apply s
    rw [map_sub,h.readout t,h.readout h.smooth,sub_self])

lemma orthogonal {v : F} (a : E) (e : P v = 0) : D₂ J 0 (D₁ f 0 a) v = 0 := by
  have g : (fun y => D₁ J y v) ∘ f =ᶠ[𝓝 0] fun _ => 0 :=
    h.stat.mono fun z k => k v e
  have x := comp₁ h.smooth (at_fixed h.unfolded v) a
  rw [read₁ h.unfolded,(same₁ g).self_of_nhds,h.base] at x
  simpa [D₁] using x.symm

theorem cubic (a b c : E) :
    D₃ (J ∘ f) 0 a b c = D₃ J 0 (D₁ f 0 a) (D₁ f 0 b) (D₁ f 0 c) := by
  rw [← read₂ (h.unfolded.comp 0 h.smooth) c a b,(same₂ (h.frozen c)).self_of_nhds,
    comp₂ h.smooth (at_fixed h.unfolded _),read₁ h.unfolded,read₂ h.unfolded,h.base]
  rw [h.regular.isSymmSndFDerivAt_of_omega _ _,h.orthogonal c (h.second_free a b),zero_add]

theorem second_equation (a b : E) {w : F} (e : P w = 0) :
    D₂ J 0 (D₂ f 0 a b) w = -D₃ J 0 (D₁ f 0 a) (D₁ f 0 b) w := by
  have g : (fun y => D₁ J y w) ∘ f =ᶠ[𝓝 0] fun _ => 0 :=
    h.stat.mono fun z k => k w e
  have x := comp₂ h.smooth (at_fixed h.unfolded w) a b
  rw [read₁ h.unfolded,read₂ h.unfolded,(same₂ g).self_of_nhds,h.base] at x
  apply eq_neg_of_add_eq_zero_left
  simpa [D₂,D₁] using x.symm

theorem quartic (a b c d : E) :
    D₄ (J ∘ f) 0 a b c d =
      D₃ J 0 (D₁ f 0 a) (D₂ f 0 b c) (D₁ f 0 d) +
      (D₃ J 0 (D₁ f 0 b) (D₂ f 0 a c) (D₁ f 0 d) +
       (D₃ J 0 (D₂ f 0 a b) (D₁ f 0 c) (D₁ f 0 d) +
        D₄ J 0 (D₁ f 0 a) (D₁ f 0 b) (D₁ f 0 c) (D₁ f 0 d))) := by
  rw [← read₃ (h.unfolded.comp 0 h.smooth) d a b c,(same₃ (h.frozen d)).self_of_nhds,
    comp₃ h.smooth (at_fixed h.unfolded _),read₁ h.unfolded,read₂ h.unfolded,
    read₂ h.unfolded,read₂ h.unfolded,read₃ h.unfolded,h.base]
  rw [h.regular.isSymmSndFDerivAt_of_omega _ _,h.orthogonal d (h.third_free a b c),zero_add]

end Critical
end YMCS.Variation
end
