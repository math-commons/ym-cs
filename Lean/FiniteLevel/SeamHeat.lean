import SeamBlocks
/-!
# Positivity on the actual sampled time scale
The step power of each Fourier block is positive from the second time on.
The proof writes it as a positive sandwich and works at singular pivots.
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
variable {I : Type} [Fintype I] {q : ℕ} {H : ℤ → Matrix I I ℂ}

lemma reverse_sum {E : Type*} [AddCommGroup E] (f : ℤ → E)
    (h : Function.Periodic f (q:ℤ)) :
    ∑ i ∈ range q, f (-(i:ℤ)) = ∑ i ∈ range q, f i := by
  rw [← sum_range_reflect (fun i : ℕ => f (-(i:ℤ))) q]
  refine Eq.trans ?_ (periodic_sum f h 1)
  refine sum_congr rfl fun i p => ?_
  have : i < q := mem_range.mp p
  rw [show -(↑(q-1-i:ℕ):ℤ) = (i:ℤ)+1-q by omega,h.sub_eq]

namespace Algebra

theorem hermitian (a : Algebra q H) (s : Fin q) : (block H s)ᴴ = block H s := by
  rw [block,conjTranspose_smul,conjTranspose_sum,star_inv₀,star_natCast]
  congr 1
  have e (i : ℤ) : (twist H s i)ᴴ = twist H s (-i) := by
    rw [twist,twist,conjTranspose_smul,a.adjoint,Complex.star_def,angle_star,mul_neg]
  simp_rw [e]
  apply reverse_sum
  intro i
  unfold twist
  rw [a.periodic i]
  exact congrArg (fun z : ℂ => z • H i) (angle_period a.width (-(s.val:ℤ)) i)

variable [DecidableEq I]

lemma power (a : Algebra q H) (s : Fin q) (n : ℕ) :
    block H s ^ (n+1) = block H s * H 0 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ' _ (n+1),ih,← Matrix.mul_assoc,a.square,Matrix.mul_assoc,pow_succ']

theorem hot (a : Algebra q H) (s : Fin q) {L : ℕ} (h : 2 ≤ L) :
    (block H s ^ L).PosSemidef := by
  obtain ⟨n,z⟩ := Nat.exists_eq_add_of_le h
  rw [z,Nat.add_comm,show n+2=n+1+1 from rfl,pow_succ,a.power]
  have b := (a.positive.pow n).mul_mul_conjTranspose_same (block H s)
  rw [a.hermitian] at b
  exact b

end Algebra

end Momentum

#print axioms Momentum.reverse_sum
#print axioms Momentum.Algebra.hermitian
#print axioms Momentum.Algebra.power
#print axioms Momentum.Algebra.hot

end FiveBox
end YMCS.Marked.FiniteLevel
