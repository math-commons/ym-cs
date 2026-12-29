import StripCutRatio
/-! Single-slice masks between zero and one give positive insertions dominated by the heat step, even though the path integral can be signed. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate Classical MatrixOrder
open Bridge YMCS.Torus.Bridge.Strip
open scoped Matrix.Norms.Operator
attribute [local instance] YMCS.Torus.Bridge.Strip.mENorm
variable {I J : Type} [Fintype I] [Fintype J] {A B : Type}
  [TopologicalSpace A] [TopologicalSpace B] [Group A] [Group B]
  [MeasurableSpace A] [MeasurableSpace B] {ν : Measure B} {ξ : Measure A}
  [BorelSpace A] [BorelSpace B] [CompactSpace A] [CompactSpace B]
  [SecondCountableTopology A] [SecondCountableTopology B]
  [IsProbabilityMeasure ξ] [IsProbabilityMeasure ν]
  {O : Bridge.Open A B J ν} (T : Gate O I)

def slice (B : Type) [MeasurableSpace B] (u : Mask A) : Mask (Patch A B 0) :=
  u.pull (p := fun z => z.1 0) (by fun_prop)

omit [MeasurableSpace A] [BorelSpace A] [BorelSpace B] [CompactSpace A] [CompactSpace B]
    [SecondCountableTopology A] [SecondCountableTopology B] [IsProbabilityMeasure ν] in
lemma sealed_positive (z : Patch A B 0) : (T.sealed z).PosSemidef := by
  simp only [Gate.sealed,core,chain,read_eq _ 0 (by decide : 0 < 1)]
  exact (O.positive _).mul_mul_conjTranspose_same _

theorem mask_positive (u : Mask (Patch A B 0)) : (T.value ξ u).PosSemidef := by
  exact mean_pos (T.integrable u) fun z => (sealed_positive T z).smul (u.pos z)

def complementMask {E : Type} [MeasurableSpace E] (u : Mask E) : Mask E :=
  ⟨fun z => 1-u.f z,measurable_const.sub u.meas,fun z => sub_nonneg.mpr (u.hi z),
    fun z => sub_le_self _ (u.pos z)⟩

theorem mask_dom (u : Mask (Patch A B 0)) : (T.heat ξ - T.value ξ u).PosSemidef := by
  have e : T.heat ξ - T.value ξ u = T.value ξ (complementMask u) := by
    unfold Gate.heat Gate.value
    rw [← integral_sub (T.integrable Mask.empty) (T.integrable u)]
    simp only [complementMask,Mask.empty,sub_smul]
  rw [e]
  exact mask_positive T _

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
