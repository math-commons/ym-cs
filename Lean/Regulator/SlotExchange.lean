import VariationChain
/-! Adjacent transpositions needed to move a gauge variation to the
last slot. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Variation
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {x : E} {f g : E → F} {H : F → G}

variable (h : ContDiffAt ℝ ω f x)
include h

lemma change₁₂ (a b c : E) : D₃ f x a b c = D₃ f x b a c :=
  DFunLike.congr_fun ((reg h).isSymmSndFDerivAt_of_omega a b) c

lemma symmetric_near (a b : E) :
    (fun z => D₁ (fun y => D₁ f y b) z a) =ᶠ[𝓝 x]
    (fun z => D₁ (fun y => D₁ f y a) z b) := by
  filter_upwards [h.eventually (by simp)] with z t
  rw [read₁ t,read₁ t]
  exact t.isSymmSndFDerivAt_of_omega a b

lemma change₂₃ (a b c : E) : D₃ f x a b c = D₃ f x a c b := by
  rw [← read₂ h c,← read₁ (at_fixed h c) b,(same₁ (symmetric_near h b c)).self_of_nhds,
    read₁ (at_fixed h b),read₂ h]

lemma fourth₁₂ (a b c d : E) : D₄ f x a b c d = D₄ f x b a c d :=
  DFunLike.congr_fun (change₁₂ (reg h) a b c) d

lemma fourth₂₃ (a b c d : E) : D₄ f x a b c d = D₄ f x a c b d :=
  DFunLike.congr_fun (change₂₃ (reg h) a b c) d

lemma fourth₃₄ (a b c d : E) : D₄ f x a b c d = D₄ f x a b d c := by
  rw [← read₃ h d,← read₂ (at_fixed h d) c,(same₂ (symmetric_near h c d)).self_of_nhds,
    read₂ (at_fixed h c),read₃ h]

end YMCS.Variation
end
