import ParityCloverFlux
/-!
# Exact vanishing of disconnected legs in the Maxwell comparison

For the mixed pair it suffices that the shear has zero mean and
that the Wilson insertion has zero mean both alone and against a
single clover at any point. No statistical independence is assumed.
-/
set_option autoImplicit false
noncomputable section
open Filter Topology MeasureTheory ProbabilityTheory Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Clover
open YMCS.Torus hiding face
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
open Matching
variable {L : ℕ+}
open YMCS.Torus.ParityClover
open YMCS.Marked.Reversal

theorem quadratic_reflect (p : Point L) (A : Config L) :
    Wilson.quadratic (cube L) (reflect p A) = -Wilson.quadratic (cube L) A := by
  let d : Site (cube L) := fun i => p i + 1
  let T := Wilson.inversion.comp (Wilson.translate d)
  have m : Wilson.pack (cube L) (reflect p A) = T (Wilson.pack (cube L) A) := by
    funext j
    change -A j.2 (p-j.1.1-stepVec L j.1.2) j.1.2 =
      -A j.2 (start j.1.1 j.1.2 + d) j.1.2
    have e : start j.1.1 j.1.2 + d = p-j.1.1-stepVec L j.1.2 := by
      funext i
      simp only [start,rev,d,Pi.add_apply,Pi.sub_apply,stepVec]
      abel
    rw [e]
  have a : ∀ u, Wilson.odd (T u) = -1 * Wilson.odd u := by
    intro u
    unfold T
    rw [ContinuousLinearMap.comp_apply,Wilson.invert,Wilson.slide,
      neg_one_mul]
  rw [Wilson.quadratic,Wilson.quadratic,m,Wilson.transform T (-1) a,neg_one_mul,neg_div]

lemma invariant (p : Point L) {u : Flux L → ℝ} (h : Poly u) :
    (∫ A, u (curvature L (reflect p A)) ∂law L) = ∫ A, u (curvature L A) ∂law L := by
  have s : Measurable (curvature L) := by
    change Measurable (fun A : Config L => fun c x a b => face (A c) x a b)
    unfold face
    fun_prop
  have k := congrArg (fun μ => ∫ z, u z ∂μ) (reflect_flux p)
  have a := h.continuous
  have f : Continuous (fun A => u (curvature L A)) := a.comp (curvature L).continuous
  rw [integral_map s.aemeasurable a.aestronglyMeasurable,
    integral_map s.aemeasurable a.aestronglyMeasurable,
    integral_map (reflect p).continuous.measurable.aemeasurable f.aestronglyMeasurable] at k
  exact k

theorem shear_mean (x : Point L) : (∫ A, mark x shear A ∂law L) = 0 := by
  have h := invariant x (tensor_poly x shear)
  simp only [← mark_eq,mark_reflect,sub_self] at h
  have e := law_single L 0
  rw [show alongZ L 0 = 0 by simp [alongZ]] at e
  rw [← h]
  simp only [mark_shear,e]

theorem phase_mean (L : ℕ+) : (∫ A, Wilson.quadratic (cube L) A ∂law L) = 0 := by
  obtain ⟨H,a,h⟩ := Wilson.flux_form L
  have k := invariant 0 a
  simp only [← h,quadratic_reflect,integral_neg] at k
  linarith

theorem phase_mark (x : Point L) (e : Label) :
    (∫ A, Wilson.quadratic (cube L) A * mark x e A ∂law L) = 0 := by
  obtain ⟨H,a,h⟩ := Wilson.flux_form L
  have k := invariant (x+x) (a.mul (tensor_poly x e))
  simp only [← h,← mark_eq,quadratic_reflect,mark_reflect,add_sub_cancel_right,
    neg_mul,integral_neg] at k
  linarith

#print axioms quadratic_reflect
#print axioms invariant
#print axioms shear_mean
#print axioms phase_mean
#print axioms phase_mark
end YMCS.Curvature.Block.Clover
end
