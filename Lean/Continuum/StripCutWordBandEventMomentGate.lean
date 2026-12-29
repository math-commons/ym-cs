import StripCutWordBandEventSingle
/-! A positive block moment estimate for each bounded slice mask and its square. Only the original integral over the gate is used. -/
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
namespace Words
open Mixed
namespace Band
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open MeasureTheory
open scoped Classical ComplexOrder ComplexConjugate MatrixOrder
variable {H : Panel} {m n s d : ℕ} {η κ : ℝ}
namespace Event
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
open MeasureTheory.SignedMeasure
variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y] {ν : SignedMeasure X}
open Matrix
open scoped Matrix.Norms.Operator
attribute [local instance] YMCS.Torus.Bridge.Strip.mENorm
variable {I J : Type} [Fintype I] [Fintype J] {A B : Type}
  [TopologicalSpace A] [TopologicalSpace B] [Group A] [Group B]
  [MeasurableSpace A] [MeasurableSpace B] {ζ : Measure B} {ξ : Measure A}
  [BorelSpace A] [BorelSpace B] [CompactSpace A] [CompactSpace B]
  [SecondCountableTopology A] [SecondCountableTopology B]
  [IsProbabilityMeasure ξ] [IsProbabilityMeasure ζ]
  {O : Bridge.Open A B J ζ} (T : Gate O I)

theorem gate_form (f : Mask (Patch A B 0)) (C D : WilsonSlice.Mat I) :
    (C * T.value ξ (f.mul f) * Cᴴ - C * T.value ξ f * Dᴴ -
      D * T.value ξ f * Cᴴ + D * T.heat ξ * Dᴴ).PosSemidef := by
  let M := fun (u : Mask (Patch A B 0)) z => u.f z • T.sealed z
  have a (u : Mask (Patch A B 0)) (P Q : WilsonSlice.Mat I) :
      Integrable (fun z => P * M u z * Q) (Bridge.Strip.base ξ ζ 0) :=
    ((T.integrable u).const_mul P).mul_const Q
  unfold Gate.heat Gate.value
  erw [← mean_sandwich (T.integrable (f.mul f)),← mean_sandwich (T.integrable f) C,
    ← mean_sandwich (T.integrable f) D,← mean_sandwich (T.integrable Mask.empty) D,
    ← integral_sub (a (f.mul f) C Cᴴ) (a f C Dᴴ),
    ← integral_sub ((a (f.mul f) C Cᴴ).sub (a f C Dᴴ)) (a f D Cᴴ),
    ← integral_add (((a (f.mul f) C Cᴴ).sub (a f C Dᴴ)).sub (a f D Cᴴ)) (a Mask.empty D Dᴴ)]
  refine mean_pos ((((a (f.mul f) C Cᴴ).sub (a f C Dᴴ)).sub (a f D Cᴴ)).add
    (a Mask.empty D Dᴴ)) fun z => ?_
  have h := (sealed_positive T z).mul_mul_conjTranspose_same (f.f z • C - D)
  simp only [Pi.sub_apply,conjTranspose_sub,conjTranspose_smul,star_trivial,Matrix.sub_mul,Matrix.mul_sub,
    Matrix.smul_mul,Matrix.mul_smul,smul_sub,smul_smul,Mask.empty,Mask.mul,M,one_smul] at h ⊢
  convert h using 1
  abel

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
