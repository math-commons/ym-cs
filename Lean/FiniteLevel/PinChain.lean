import PinCooling
/-!
# A lower bound at one wall forces all dyadic partition moments at once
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

def layers (μ : Measure X) [IsFiniteMeasure μ] : ℕ → Kernel X J
  | 0 => K
  | n+1 => (layers μ n).square μ

theorem pin_chain (s : K.adj = K) {t : ℝ} (p : 0 ≤ t) {x : X}
    (v : t * K.diagonal μ x < (K.square μ).diagonal μ x) (n : ℕ) :
    t^(2^n) * K.diagonal μ x < (K.pin x).pairing (K.layers μ (n+1)) μ := by
  induction n with
  | zero =>
    rw [layers,layers,K.pinned_return s,pow_zero,pow_one]
    exact v
  | succ n ih =>
    have h := (pow_lt_pow_left₀ ih (mul_nonneg (pow_nonneg p _) (K.diag_nn x))
      (show 2 ≠ (0:ℕ) by decide)).trans_le (K.pin_double _ x)
    rw [mul_pow,sq (K.diagonal μ x),← mul_assoc,mul_comm (K.diagonal μ x)] at h
    rw [pow_succ 2 n,pow_mul,layers]
    exact lt_of_mul_lt_mul_right h (K.diag_nn _)

theorem partition_floor (s : K.adj = K) {t : ℝ} (p : 0 ≤ t) {x : X}
    (v : t * K.diagonal μ x < (K.square μ).diagonal μ x) (n : ℕ) :
    t^(2^(n+1)) < (K.layers μ (n+1)).mass μ := by
  have u := K.pin_chain s p v n
  have h₀ := ((K.pin x).cs (K.layers μ (n+1)) (μ:=μ)).trans
    (mul_le_mul_of_nonneg_right (K.pin_bound x) (mass_nn _))
  have h := (pow_lt_pow_left₀ u (mul_nonneg (pow_nonneg p _) (K.diag_nn x))
    (show 2 ≠ (0:ℕ) by decide)).trans_le h₀
  rw [mul_pow,mul_comm ((K.diagonal μ x)^2)] at h
  rw [pow_succ 2 n,pow_mul]
  exact lt_of_mul_lt_mul_right h (sq_nonneg _)

end Kernel

#print axioms Kernel.pin_chain
#print axioms Kernel.partition_floor

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
