import ContourMotion
/-!
# The derivative of the density times its Jacobian is an exact divergence
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Contour.Shift.Density

open MeasureTheory Set Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
variable {p : Shift E F} (f : p.Density)


lemma rm (A : F →L[ℂ] ℂ) (c : ℝ) (x : F) : A (c • x) = c • A x :=
  (A.restrictScalars ℝ).map_smul c x

def velocity (s : ℝ) (w : E) :=
  f.directional s w p.u + Complex.I * f.directional s w p.v

lemma velocity_eq (s : ℝ) (w : E) :
    f.velocity s w = (p.χ w • f.D (p.motion s w) p.q) * p.J s w +
      f.f (p.motion s w) * p.slope w := by
  simp only [velocity, directional, J, slope,q, map_add, map_smul, rm,
    Complex.real_smul,smul_eq_mul]
  ring

lemma jac (p : Shift E F) (s : ℝ) (w : E) :
    HasDerivAt (fun r : ℝ => p.J r w) (p.slope w) s := by
  simpa [J,Complex.real_smul] using
    (((hasDerivAt_id' s).smul_const (p.slope w)).const_add (1 : ℂ))

lemma derivative (s : ℝ) (hs : s ∈ Icc (-1 : ℝ) 2) (w : E) (hw : w ∈ p.K) :
    HasDerivAt (fun r : ℝ => f.pull r w) (f.velocity s w) s := by
  rw [velocity_eq]
  have hm : HasDerivAt (fun r : ℝ => p.motion r w) (p.χ w • p.q) s := by
    simpa [motion] using
      (((hasDerivAt_id' s).smul_const p.q).const_smul (p.χ w)).const_add (p.embed w)
  have h := ((f.has s w ⟨hs,hw⟩).restrictScalars ℝ).comp_hasDerivAt s hm
  simpa only [ContinuousLinearMap.coe_restrictScalars',rm]
    using! h.mul (jac p s w)

lemma cf : ContinuousOn (fun a : ℝ × E => f.f (p.motion a.1 a.2)) p.box :=
  fun a ha => ((f.has a.1 a.2 ha).continuousAt.comp (f := fun a : ℝ × E => p.motion a.1 a.2)
    (p.contMotion.continuousAt (x := a))).continuousWithinAt

lemma cd (d : E) : ContinuousOn (fun a : ℝ × E => f.directional a.1 a.2 d) p.box := by
  have hg : Continuous (fun a : ℝ × E => p.grad a.2 d) :=
    (p.cont.comp continuous_snd).clm_apply continuous_const
  exact (hg.continuousOn.smul f.cf).add ((p.contχ.comp continuous_snd).continuousOn.smul
    (f.cont.clm_apply ((continuous_const.add
      (hg.smul (continuous_fst.smul continuous_const))).continuousOn)))

lemma cv : ContinuousOn (fun a : ℝ × E => f.velocity a.1 a.2) p.box :=
  (f.cd p.u).add (continuousOn_const.mul (f.cd p.v))

lemma cp : ContinuousOn (fun a : ℝ × E => f.pull a.1 a.2) p.box :=
  f.cf.mul ((continuous_const.add ((Complex.continuous_ofReal.comp continuous_fst).mul
    (p.contSlope.comp continuous_snd))).continuousOn)

#print axioms velocity_eq
#print axioms derivative
#print axioms cv

end YMCS.Contour.Shift.Density
