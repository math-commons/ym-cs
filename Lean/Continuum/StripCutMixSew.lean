import StripCutWitness
/-! Two distinct bounded spatial masks. The first test is the adjoint slot and occurs on the later slice. -/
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
namespace Mixed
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

def ordered (B : Type) [MeasurableSpace B] (u v : Mask A) (m n : ℕ) :
    Mask (Patch A B (span2 m n)) :=
  YMCS.Torus.Bridge.Strip.concat rfl (run B v n) (run B u m)

omit [TopologicalSpace A] [TopologicalSpace B] [Group A] [Group B]
  [BorelSpace A] [BorelSpace B] [CompactSpace A] [CompactSpace B]
  [SecondCountableTopology A] [SecondCountableTopology B] in
lemma read_ordered (u v : Mask A) (m n : ℕ) (z : Patch A B (span2 m n)) :
    (ordered B u v m n).f z = v.f (z.1 0) * u.f (z.1 ⟨n+2,by unfold span2; omega⟩) := by
  simp only [ordered,run,concat_eq,slice,Mask.pull,Mask.empty,mul_one,left,right]
  congr 3
  apply congrArg z.1
  apply Fin.ext
  simp
  omega

variable [DecidableEq I] [IsTopologicalGroup A] [IsTopologicalGroup B]
    [ξ.IsHaarMeasure] [ν.IsHaarMeasure]

theorem ordered_value (u v : Mask A) (m n : ℕ) :
    T.value ξ (ordered B u v m n) =
    T.heat ξ ^ (m+1) * (T.value ξ (slice B u))ᴴ * T.heat ξ ^ (n+1) * T.value ξ (slice B v) := by
  rw [ordered,T.join,run_value,run_value,(mask_positive T _).1.eq,Matrix.mul_assoc]
  simp only [Matrix.mul_assoc]

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
