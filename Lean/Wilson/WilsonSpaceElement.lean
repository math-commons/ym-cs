import WilsonSpaceStrong
import Mathlib.Analysis.Complex.LocallyUniformLimit
/-!
# Holomorphic matrix elements against every finite combination of regularized states
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked
variable {W : ℕ → ℕ → ℝ → ℂ}
  {g : JointPositive W} {c : ∀ i j, ContinuousOn (W i j) (Set.Ioo 0 1)}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {φ : Point → E} (u : Represents W g c φ)


include u

theorem Represents.element (p : ℕ) (x : Point) :
    DifferentiableOn ℂ (fun z => ⟪φ x,state φ p z⟫_ℂ) zone := by
  have d : DifferentiableOn ℂ
      (fun z => kernel W g c p x.1 (z + conj x.2.val)) zone := by
    intro z h
    have a := (kernel_strip g c p x.1 _ (add_zone h x.2.2)).differentiableAt
    exact (a.fun_comp' (f:=fun z => z+conj x.2.val) z
      (differentiableAt_id.add_const _)).differentiableWithinAt
  refine d.congr ?_
  intro z h
  rw [state_value _ h,u.inner,pair]

theorem Represents.element_span (p : ℕ) {x : E}
    (v : x ∈ Submodule.span ℂ (Set.range φ)) :
    DifferentiableOn ℂ (fun z => ⟪x,state φ p z⟫_ℂ) zone := by
  induction v using Submodule.span_induction with
  | mem y h => obtain ⟨w,rfl⟩ := h; exact u.element p w
  | zero => simp only [inner_zero_left]; exact differentiableOn_const _
  | add x y _ _ f h => simp_rw [inner_add_left]; exact f.add h
  | smul a x _ f => simp_rw [inner_smul_left]; exact differentiableOn_const _ |>.mul f

#print axioms Represents.element
#print axioms Represents.element_span
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
