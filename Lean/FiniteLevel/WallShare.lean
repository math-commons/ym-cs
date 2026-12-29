import WallPin
/-!
# An arbitrary pinned return is bounded by the thermal Hilbert-Schmidt norm
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open scoped Matrix.Norms.Operator
attribute [local instance] mENorm
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X] [SecondCountableTopology X]
  {μ : Measure X} [IsFiniteMeasure μ]

namespace Kernel
variable (K L R : Kernel X J)

def square (K : Kernel X J) (μ : Measure X) [IsFiniteMeasure μ] :=
  K.adj.join K μ

lemma square_adj : (K.square μ).adj = K.square μ := by
  rw [square,adj_join]
  have e : K.adj.adj = K := by
    ext x y : 1
    exact conjTranspose_conjTranspose _
  rw [e]

theorem pinned_return (h : K.adj = K) (x : X) :
    (K.pin x).pairing (K.square μ) μ = (K.square μ).diagonal μ x := by
  rw [pin_trace]
  have u : (K.adj.join (K.square μ) μ).join K μ =
      (K.square μ).adj.join (K.square μ) μ := by
    rw [square_adj,square,h,associative,associative,associative]
  rw [u,diag_trace,Complex.ofReal_re]

theorem pinned_le (h : K.adj = K) (x : X) :
    ((K.square μ).diagonal μ x)^2 ≤ (K.diagonal μ x)^2 * (K.square μ).mass μ := by
  rw [← K.pinned_return h]
  exact ((K.pin x).cs (K.square μ)).trans
    (mul_le_mul_of_nonneg_right (K.pin_bound x) (mass_nn _))

lemma integrated_floor (b : ℝ) (v : b * (K.mass μ)^2 < (K.square μ).mass μ) :
    ∃ x, b * K.mass μ * K.diagonal μ x < (K.square μ).diagonal μ x := by
  by_contra! no
  have t := integral_mono (μ:=μ) (continuous_int (K.square μ).diag_cont)
    (continuous_int (continuous_const.mul K.diag_cont)) no
  simp only [Pi.mul_apply,integral_const_mul] at t
  apply v.not_ge
  rw [sq,← mul_assoc]
  exact t

theorem from_pin {b : ℝ} (p : 0 < b) (h : K.adj = K) {x : X}
    (v : b * K.mass μ * K.diagonal μ x < (K.square μ).diagonal μ x) :
    b^2 * (K.mass μ)^2 < (K.square μ).mass μ := by
  have u := (pow_lt_pow_left₀ v (mul_nonneg (mul_nonneg p.le K.mass_nn) (K.diag_nn x))
    (show 2 ≠ (0:ℕ) by decide)).trans_le (K.pinned_le h x)
  rw [mul_pow,mul_pow,mul_comm _ ((K.square μ).mass μ)] at u
  exact lt_of_mul_lt_mul_right u (sq_nonneg _)

end Kernel

#print axioms Kernel.square_adj
#print axioms Kernel.pinned_return
#print axioms Kernel.pinned_le
#print axioms Kernel.integrated_floor
#print axioms Kernel.from_pin

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
