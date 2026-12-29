import DepthTogether
import StableHessian
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff Classical
noncomputable section
namespace YMCS.Variation.Depth
open YMCS.Stationary
variable {E F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
  {y y' : ℕ → E × F → ℝ}

def normalOp (y : E × F → ℝ) (u : E) : F →L[ℝ] F :=
  (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (Stationary.block y (u,0))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
lemma score_eq {f : E × F → ℝ} (h : ContDiffAt ℝ ω f 0) :
    (fun z : E × F => (D₁ f z).comp (ContinuousLinearMap.inr ℝ E F)) =ᶠ[𝓝 0] score f := by
  filter_upwards [h.eventually (by simp)] with p hp
  exact ((der hp).comp p.2 (hasFDerivAt_prodMk_right (𝕜 := ℝ) p.1 p.2)).fderiv.symm

lemma Together.normal (a : Together y y') :
    Together (fun i => normalOp (y i)) (fun i => normalOp (y' i)) := by
  have j := a.deriv.post (f := fun X => X.comp (ContinuousLinearMap.inr ℝ E F))
    (contDiff_id.clm_comp contDiff_const)
  have v : Together (fun i => score (y i)) (fun i => score (y' i)) :=
    j.congr (fun i => score_eq (a.fst i)) (fun i => score_eq (a.snd i))
  have w := v.deriv.post (f := fun X => X.comp (ContinuousLinearMap.inr ℝ E F))
    (contDiff_id.clm_comp contDiff_const)
  have k := w.comp (Together.same (ContinuousLinearMap.inl ℝ E F).contDiff.contDiffAt)
    (fun _ => map_zero _) (fun _ => map_zero _)
  let D : (F →L[ℝ] ℝ) →L[ℝ] F :=
    (InnerProductSpace.toDual ℝ F).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact k.post (f := fun X => D.comp X) (contDiff_const.clm_comp contDiff_id)

omit [FiniteDimensional ℝ E] in
lemma normal_pair (f : E × F → ℝ) {u : E} (q : ContDiffAt ℝ ω f (u,0)) (x y : F) :
    inner ℝ (normalOp f u x) y = D₂ (fun v => f (u,v)) 0 x y := by
  rw [show D₂ (fun v => f (u,v)) 0 = Stationary.block f (u,0) from vertical q]
  exact Stationary.pairing _ _ _ _
end YMCS.Variation.Depth
end
