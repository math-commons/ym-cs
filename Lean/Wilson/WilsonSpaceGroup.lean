import WilsonSpaceTranslate
/-!
# A common group of unitaries on the thermal Hilbert space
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

variable [CompleteSpace E]


omit [CompleteSpace E] in
lemma Represents.ext (u : Represents W g c φ) {A B : E →ₗᵢ[ℂ] E}
    (p : ∀ x, A (φ x) = B (φ x)) : A = B := by
  have e : ⇑A = ⇑B := by
    apply Continuous.ext_on u.total A.continuous B.continuous
    intro y h
    change y ∈ Submodule.span ℂ (Set.range φ) at h
    induction h using Submodule.span_induction with
    | mem y h => obtain ⟨x,rfl⟩ := h; exact p x
    | zero => simp
    | add _ _ _ _ e f => rw [map_add,map_add,e,f]
    | smul _ _ _ h => rw [map_smul,map_smul,h]
  exact DFunLike.coe_injective e

namespace Represents

def translate (u : Represents W g c φ) (t : ℝ) : E →ₗᵢ[ℂ] E :=
  (u.unitary t).choose

theorem acts (t : ℝ) (x : Point) :
    u.translate t (φ x) = φ (move t x) := (u.unitary t).choose_spec _

theorem compose (s t : ℝ) : u.translate (s+t) = (u.translate s).comp (u.translate t) := by
  refine u.ext (fun x => ?_)
  change _ = u.translate s (u.translate t (φ x))
  rw [acts,move_add,acts,acts]

theorem identity : u.translate 0 = LinearIsometry.id (R:=ℂ) := by
  refine u.ext (fun x => ?_)
  rw [acts,move_zero]
  rfl

theorem inverse (t : ℝ) (y : E) : u.translate t (u.translate (-t) y) = y := by
  change ((u.translate t).comp (u.translate (-t))) y = y
  rw [← compose,add_neg_cancel,identity]
  rfl

def evolution (u : Represents W g c φ) (t : ℝ) : E ≃ₗᵢ[ℂ] E :=
  LinearIsometryEquiv.ofSurjective (u.translate t) (fun y => ⟨u.translate (-t) y,u.inverse t y⟩)

theorem evolve (t : ℝ) (y : E) : u.evolution t y = u.translate t y := rfl

end Represents

#print axioms Represents.ext
#print axioms Represents.acts
#print axioms Represents.compose
#print axioms Represents.identity
#print axioms Represents.inverse
#print axioms Represents.evolve
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
