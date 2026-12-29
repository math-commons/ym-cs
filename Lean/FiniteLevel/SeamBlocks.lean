import SeamFourier
/-!
# Fourier blocks of a one-step transfer with a shifted seam
These matrices are allowed to have kernels. No action on a chosen
factorization of the integrated kernel is assumed.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Momentum
open Matrix
open scoped ComplexConjugate MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] {q : ℕ}

structure Algebra (q : ℕ) (H : ℤ → Matrix I I ℂ) : Prop where
  width : 0 < q
  periodic : Function.Periodic H (q:ℤ)
  adjoint : ∀ m, (H m)ᴴ = H (-m)
  combine : ∀ m n, H m * H n = H (m+n) * H 0
  positive : (H 0).PosSemidef

variable {H : ℤ → Matrix I I ℂ}

def twist (H : ℤ → Matrix I I ℂ) (s : Fin q) (m : ℤ) :=
  angle q (-(s.val:ℤ)*m) • H m

def block (H : ℤ → Matrix I I ℂ) (s : Fin q) :=
  (q:ℂ)⁻¹ • ∑ i ∈ range q, twist H s i

namespace Algebra

lemma move (a : Algebra q H) (s : Fin q) (m : ℤ) :
    block H s = (q:ℂ)⁻¹ • ∑ i ∈ range q, twist H s (i+m) := by
  rw [block,periodic_sum _ (show Function.Periodic (twist H s) (q:ℤ) from ?_)]
  intro i
  unfold twist
  rw [a.periodic i]
  exact congrArg (fun z : ℂ => z • H i) (angle_period a.width (-(s.val:ℤ)) i)

theorem absorb (a : Algebra q H) (s : Fin q) (m : ℤ) :
    block H s * H m = angle q (s.val*m) • (block H s * H 0) := by
  conv_rhs => rw [a.move s m]
  conv_lhs => rw [block]
  simp only [Matrix.smul_mul,Matrix.sum_mul,Finset.smul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [twist,twist,Matrix.smul_mul,Matrix.smul_mul,a.combine,smul_comm (angle _ _) (q:ℂ)⁻¹,
    smul_smul (angle _ _) (angle _ _),← add]
  congr 3
  ring

theorem square (a : Algebra q H) (s : Fin q) :
    block H s * block H s = block H s * H 0 := by
  have e (i : ℕ) : block H s * twist H s i = block H s * H 0 := by
    rw [twist,Matrix.mul_smul,a.absorb,smul_smul,← add,neg_mul,neg_add_cancel]
    simp [angle]
  conv_lhs => rhs; rw [block]
  rw [Matrix.mul_smul,Matrix.mul_sum]
  simp_rw [e]
  rw [sum_const,card_range,← Nat.cast_smul_eq_nsmul ℂ,inv_smul_smul₀]
  exact_mod_cast a.width.ne'

theorem commute (a : Algebra q H) (s : Fin q) :
    Commute (block H s) (H 0) := by
  change block H s * H 0 = H 0 * block H s
  rw [block,Matrix.smul_mul,Matrix.mul_smul,Matrix.sum_mul,Matrix.mul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [twist,Matrix.smul_mul,Matrix.mul_smul,a.combine 0 i,zero_add]

end Algebra
end Momentum

#print axioms Momentum.Algebra.move
#print axioms Momentum.Algebra.absorb
#print axioms Momentum.Algebra.square
#print axioms Momentum.Algebra.commute

end FiveBox
end YMCS.Marked.FiniteLevel
