import StripCutWordBandEventL2WilsonDispTwistPair
/-! A spatial event lifts to the identical spacetime cylinder at every level, including the pure Wilson comparison. -/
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
namespace Density
variable {ρ : Measure X} {w g : X → ℝ} {c : ℝ}
namespace Wilson
open Vacuum Vacuum.Slice.Continuation
variable {N : Shape} {ρ : Measure X} {c : ℝ}
namespace Dispersion
variable {J I : Type} [Fintype J]
namespace Twist
open Rectangle Function
variable {β : ℝ}
variable {A B : ℕ}

def cylinder (m n : ℕ) (S : Set (SliceSpace A B)) :=
  (fun U => Plane.links (N:=dim (size 0 (m+1) (n+1)) A B) (stamp A B m n) U (level m n)) ⁻¹' S

lemma lift_event (p : 0 ≤ β) (k : ℤ) (m n : ℕ) {S : Set (SliceSpace A B)}
    (h : MeasurableSet S) :
    (law β k A B m n).real S = testCharge β k (cylinder m n S) := by
  have a : MeasurableSet (cylinder m n S) :=
    (slice_map_cont (stamp A B m n) (level m n)).measurable h
  rw [law_event p k m n h,marked,entryWord,expected,testCharge,← integral_indicator a]
  congr 2
  apply integral_congr_ae
  refine .of_forall fun U => ?_
  dsimp only
  rw [single_read]
  let x : SliceSpace A B := Plane.links (N:=dim (size 0 (m+1) (n+1)) A B) (stamp A B m n) U (level m n)
  by_cases e : U ∈ cylinder m n S
  · rw [Set.indicator_of_mem e]
    change S.indicator (fun _ => (1:ℝ)) x • _ = _
    rw [Set.indicator_of_mem (show x ∈ S from e),one_smul]
  rw [Set.indicator_of_notMem e]
  change S.indicator (fun _ => (1:ℝ)) x • _ = _
  rw [Set.indicator_of_notMem (show x ∉ S from e),zero_smul]

theorem paired_law (p : 0 ≤ β) (k : ℤ) (m n : ℕ) {S : Set (SliceSpace A B)}
    (h : MeasurableSet S) :
    let N := dim (size 0 (m+1) (n+1)) A B
    ((law β k A B m n).real S)^2 * ‖Torus.Z N β k‖^2 ≤
      ((law β 0 A B m n).real S * (∫ U, Torus.gauge β U ∂prior N)) *
        charged β k (cylinder m n S) := by
  intro N
  rw [lift_event p k m n h,lift_event p 0 m n h,local_zero]
  exact pair_event _ _ _

end Twist

end Dispersion

end Wilson

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
