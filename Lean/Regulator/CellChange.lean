import CellKick
set_option autoImplicit false
open MeasureTheory Finset Matrix
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus
noncomputable section
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
variable {K L : X → X → ℂ}

namespace Rigid
open WilsonFree
variable {N M : Shape}

def act (p : Order) (N : Shape) : Point (N ∘ p) ≃ Point N :=
  Equiv.prodCongr (turn p N) (Equiv.refl _)

variable {S : Two} {b : Bool} {p : Order}

lemma kick_move (e : ∀ i, S * gamma i = change b (gamma (p i)) * S)
    (i : Axis) (z w : ℂ) :
    S * kick false i z w = kick b (p i) z w * S := by
  have q : change false (gamma i) = gamma i := rfl
  simp only [kick,q,Matrix.mul_add,Matrix.add_mul,mul_smul_comm,smul_mul_assoc,
    Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Matrix.one_mul,e]

lemma jump_act (p : Order) (U : Field N) (i : Axis) (x y : Point (N ∘ p)) :
    jump (axisMap p U) i x y = jump U (p i) (act p N x) (act p N y) :=
  hop_shift p U x.1 y.1 x.2 y.2 i

lemma intertwines (e : ∀ i, S * gamma i = change b (gamma (p i)) * S)
    (U : Field N) (x y : Point (N ∘ p)) :
    S * fiber false (axisMap p U) x y = fiber b U (act p N x) (act p N y) * S := by
  rw [fiber,fiber,Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_sum,Matrix.sum_mul]
  simp only [Equiv.apply_eq_iff_eq,mul_smul_comm,smul_mul_assoc,Matrix.mul_one,Matrix.one_mul]
  congr 1
  refine Fintype.sum_equiv p _ _ fun i => ?_
  rw [jump_act,jump_act,kick_move e]

def partner (b : Bool) (U : Field N) := if b then (dirac U)ᴴ else dirac U

lemma partner_entry (b : Bool) (U : Field N) (x y : Point N) (s t : Spin) :
    fiber b U x y s t = partner b U (state x s) (state y t) := by
  cases b
  · exact fiber_entry _ _ _ _ _
  rw [← fiber_star,conjTranspose_apply,fiber_entry]
  rfl

end Rigid

end
end YMCS.Torus
