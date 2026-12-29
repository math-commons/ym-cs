import CoolEquivalence
/-!
# A conditional gain detects an indexed column with a linearly large share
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
variable (K : Kernel X Unit)

variable {ν : Measure X} [IsFiniteMeasure ν]
variable {I : Type} [Fintype I] (ξ : I → Measure X) [∀ i, IsFiniteMeasure (ξ i)]

theorem local_return (s : K.adj = K) (d : ν ≤ μ)
    {w : X → ℝ} (cw : Continuous w) (p : ∀ x, 0 < w x) {b : ℝ}
    (no : ∀ x, (K.square μ).diagonal μ x ≤ b * K.diagonal μ x) :
    (K.portion μ ν)^2 - K.conditional μ ν w ≤ b * K.portion μ ν := by
  have u := K.conditional_bound (ν:=ν) (μ:=μ) s cw p
  have a (x : X) : (K.square μ).diagonal ν x ≤ (K.square μ).diagonal μ x :=
    integral_mono_measure d (Eventually.of_forall fun _ => size_nn _)
      (continuous_int (size_cont.comp ((K.square μ).smooth continuous_id continuous_const)))
  have h : (K.square μ).mass ν ≤ b * K.portion μ ν := by
    rw [mass,portion,← integral_const_mul]
    exact integral_mono (continuous_int (K.square μ).diag_cont)
      (continuous_int (continuous_const.mul K.diag_cont)) (fun x => (a x).trans (no x))
  linarith only [u,h]

theorem detect_sector (s : K.adj = K) (d : ∀ i, ξ i ≤ μ)
    {w : I → X → ℝ} (cw : ∀ i, Continuous (w i)) (p : ∀ i x, 0 < w i x)
    {v a b : ℝ} (ha : 0 < a) (hv : 0 < v) (q : Fintype.card I * b < v*a)
    (z : 0 < K.mass μ)
    (cover : a * K.mass μ ≤ ∑ i, K.portion μ (ξ i))
    (h : (∑ i, K.conditional μ (ξ i) (w i)) ≤
      (1-v) * ∑ i, (K.portion μ (ξ i))^2) :
    ∃ x, b * K.mass μ * K.diagonal μ x < (K.square μ).diagonal μ x := by
  by_contra! no
  have t := Finset.sum_le_sum (s:=Finset.univ) (fun i _ =>
    K.local_return s (d i) (cw i) (p i) no)
  rw [Finset.sum_sub_distrib,← Finset.mul_sum] at t
  let S := ∑ i, K.portion μ (ξ i)
  have u : 0 < S := lt_of_lt_of_le (mul_pos ha z) cover
  have g : v * (∑ i, (K.portion μ (ξ i))^2) ≤ b * K.mass μ * S := by
    unfold S
    linarith only [t,h]
  have y : (Fintype.card I:ℝ) * b * K.mass μ < v*S := by
    apply (mul_lt_mul_of_pos_right q z).trans_le
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left cover hv.le
  have e : S^2 ≤ Fintype.card I * ∑ i, (K.portion μ (ξ i))^2 := squares _
  linarith only [mul_lt_mul_of_pos_right y u,mul_le_mul_of_nonneg_left e hv.le,
    mul_le_mul_of_nonneg_left g (show (0:ℝ) ≤ Fintype.card I by positivity)]

end Kernel

#print axioms Kernel.local_return
#print axioms Kernel.detect_sector

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
