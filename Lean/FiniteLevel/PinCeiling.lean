import PinChain
/-!
# A fixed finite number of doublings replaces a squared share by a linear threshold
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

variable {b C : ℝ} {d : ℕ}

lemma layer_ceiling {z : ℕ → ℝ} (c : 0 < C) (p : ∀ n, 0 ≤ z n)
    (v : ∀ i ≤ d, C * z (i+1) ≤ (z i)^2) (n : ℕ) (u : n ≤ d+1) :
    z n ≤ C * (z 0 / C) ^ (2^n) := by
  induction n with
  | zero => rw [pow_zero,pow_one,mul_div_cancel₀ _ c.ne']
  | succ n ih =>
    apply le_of_mul_le_mul_left _ c
    apply (v n (by omega)).trans
    apply (pow_le_pow_left₀ (p n) (ih (by omega)) 2).trans_eq
    rw [pow_succ 2 n,pow_mul,mul_pow,sq C,mul_assoc]

theorem choose_layer {z : ℕ → ℝ} (c : 0 < C) (p : ∀ n, 0 ≤ z n)
    (t : C ≤ (b*C)^(2^(d+1))) (h : (b*z 0)^(2^(d+1)) < z (d+1)) :
    ∃ i ≤ d, (z i)^2 < C * z (i+1) := by
  by_contra! no
  have q := h.trans_le (layer_ceiling c p no (d+1) le_rfl)
  have u := mul_le_mul_of_nonneg_right t (pow_nonneg (div_nonneg (p 0) c.le) (2^(d+1)))
  rw [← mul_pow,mul_assoc,mul_div_cancel₀ _ c.ne'] at u
  exact q.not_ge u

theorem finite_depth (h : 1 < b*C) : ∃ d : ℕ, C ≤ (b*C)^(2^(d+1)) := by
  obtain ⟨n,v⟩ := pow_unbounded_of_one_lt C h
  exact ⟨n,v.le.trans (pow_le_pow_right₀ h.le (by
    have := Nat.lt_two_pow_self (n:=n+1)
    omega))⟩

namespace Kernel
variable [MeasurableSpace X] [CompactSpace X] [T2Space X] [BorelSpace X]
  [SecondCountableTopology X] {μ : Measure X} [IsFiniteMeasure μ] (K : Kernel X J)

theorem cool (s : K.adj = K) (p : 0 < b) (c : 0 < C)
    (t : C ≤ (b*C)^(2^(d+1))) {x : X}
    (v : b * K.mass μ * K.diagonal μ x < (K.square μ).diagonal μ x) :
    ∃ i ≤ d, ((K.layers μ i).mass μ)^2 < C * (K.layers μ (i+1)).mass μ :=
  choose_layer (z:=fun i => (K.layers μ i).mass μ) c (fun _ => mass_nn _) t
    (K.partition_floor s (mul_nonneg p.le K.mass_nn) v d)

end Kernel

#print axioms layer_ceiling
#print axioms choose_layer
#print axioms finite_depth
#print axioms Kernel.cool

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
