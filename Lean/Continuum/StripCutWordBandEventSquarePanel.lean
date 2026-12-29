import StripCutWordBandEventMomentGate
import StripCutWordBandEventDomination
/-! Realize a test, its square and the identity simultaneously, retaining positivity of the moment block and of the discrepancy. -/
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
section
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

lemma square_dom (f : Mask (Patch A B 0)) :
    (T.value ξ f - T.value ξ (f.mul f)).PosSemidef := by
  unfold Gate.value
  rw [← integral_sub (T.integrable f) (T.integrable (f.mul f))]
  refine mean_pos ((T.integrable f).sub (T.integrable (f.mul f))) fun z => ?_
  change (f.f z • T.sealed z - (f.f z*f.f z) • T.sealed z).PosSemidef
  rw [← sub_smul]
  exact (sealed_positive T z).smul (sub_nonneg.mpr (mul_le_of_le_one_right (f.pos z) (f.hi z)))
end

open Matrix
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

set_option maxHeartbeats 2400000 in
theorem squares (p : 0 ≤ β) (k : ℤ) (A B j : ℕ) :
    ∃ H : Panel, Reads H β k A B j ∧ ∃ P : SliceTest A B → WilsonSlice.Mat H.J,
      P .empty = H.T ∧ (∀ u, (P u).PosSemidef) ∧
      (∀ u, Schwarz H (P u) (P (u.mul u))) ∧
      (∀ u, (P u-P (u.mul u)).PosSemidef) ∧
      ∀ (u v : SliceTest A B) (m n : ℕ), cross H (P u) (P v) (m+1) (n+1) =
        measuredCharge β j k.natAbs (wordMask (single A B u) (single A B v) m n) := by
  let D := dim 1 A B
  obtain ⟨J,f,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) k.natAbs
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (model (N := D) p j h)
  refine ⟨⟨I,i,inferInstance,T.heat (sides D),T.positive⟩,?_,?_⟩
  · rintro (_|n) q
    · omega
    obtain ⟨z,t,_⟩ := trace_lower p j k.natAbs (dim (n+1) A B)
    rw [Bridge.Chart.signedSum,t,Complex.ofReal_re,← t,charged (height A B q) p j h]
    exact T.trace_powers n
  refine ⟨fun u => T.value (sides D) (slice (Line D) u),rfl,fun _ => mask_positive T _,?_,?_,?_⟩
  · intro u
    have e := gate_form (ξ := sides D) T (slice (Line D) u) (T.heat (sides D))
      (T.value (sides D) (slice (Line D) u))
    rw [(T.positive (μ := sides D)).1.eq,
      (mask_positive (ξ := sides D) T (slice (Line D) u)).1.eq] at e
    exact e
  · intro u
    exact square_dom T (slice (Line D) u)
  intro u v m n
  exact sandwich_identity (N := dim (size 0 (m+1) (n+1)) A B) (p := p) (j := j) (h := h)
    ((height A B (size_pos 0 (m+1) (n+1))).trans (length_eq 0 m n)) T
      (single A B u) (single A B v)

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
