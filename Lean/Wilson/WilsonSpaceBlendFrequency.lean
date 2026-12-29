import WilsonSpaceBlendSmall
/-!
# Normalized spatial characters and common translations
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


variable {G : Type} [AddCommGroup G] [Fintype G]
    {K : G → ℂ} (a : LinkRP.formPositive (fun x y => K (x-y)))


def frequency (χ : AddChar G ℂ) (x : G) := χ x / (Fintype.card G:ℂ)

lemma frequency_norm (χ : AddChar G ℂ) : ∑ x, ‖frequency χ x‖ = 1 := by
  simp [frequency,χ.norm_apply,Fintype.card_ne_zero]

lemma frequency_shift (χ : AddChar G ℂ) (x y : G) :
    frequency χ (x+y) = χ y * frequency χ x := by
  rw [frequency,frequency,χ.map_add_eq_mul,mul_comm (χ x),mul_div_assoc]

def modePair (K : G → ℂ) (χ ψ : AddChar G ℂ) :=
  stencil (frequency χ) (frequency ψ) (fun x y => K (x-y))

lemma mode_joint (K : G → ℂ) (χ ψ : AddChar G ℂ) (v : G) :
    modePair K χ ψ = χ v * conj (ψ v) * modePair K χ ψ := by
  rw [modePair,stencil,mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight v) _ _ ?_
  intro x
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.subRight v) _ _ ?_
  intro y
  change _ = χ v * conj (ψ v) * (frequency χ (x-v) * conj (frequency ψ (y-v)) *
    K ((x-v)-(y-v)))
  have u := frequency_shift χ (x-v) v
  have t := frequency_shift ψ (y-v) v
  rw [sub_add_cancel] at u t
  rw [u,t,map_mul,sub_sub_sub_cancel_right]
  ring

#print axioms frequency_norm
#print axioms frequency_shift
#print axioms mode_joint
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
