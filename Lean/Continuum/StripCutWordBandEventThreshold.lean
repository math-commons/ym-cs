import StripCutWordBandEventAttain
/-! A measurable mask splits exactly into its first binary digit and a new mask with values in the same interval. -/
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

def flag (S : Set X) (h : MeasurableSet S) : Mask X where
  f x := S.indicator (fun _ => (1:ℝ)) x
  meas := measurable_const.indicator h
  pos x := by by_cases a : x ∈ S <;> simp [a]
  hi x := by by_cases a : x ∈ S <;> simp [a]

def Binary (f : Mask X) := ∃ S : Set X, ∃ h : MeasurableSet S, f = flag S h

lemma flag_all : flag (Set.univ : Set X) MeasurableSet.univ = .empty := by
  unfold flag Mask.empty
  simp

theorem split_mask (f : Mask X) :
    ∃ b g : Mask X, Binary b ∧ ∀ x, 2*f.f x = b.f x + g.f x := by
  let S := {x : X | 1/2 ≤ f.f x}
  have h : MeasurableSet S := measurableSet_le measurable_const f.meas
  let b := flag S h
  have z (x : X) : 0 ≤ 2*f.f x-b.f x ∧ 2*f.f x-b.f x ≤ 1 := by
    by_cases e : x ∈ S
    · simp only [b,flag,Set.indicator_of_mem e]
      change 1/2 ≤ f.f x at e
      constructor <;> linarith only [e,f.hi x]
    simp only [b,flag,Set.indicator_of_notMem e]
    change ¬ 1/2 ≤ f.f x at e
    constructor <;> linarith only [e,f.pos x]
  let g : Mask X := ⟨fun x => 2*f.f x-b.f x,(measurable_const.mul f.meas).sub b.meas,
    fun x => (z x).1,fun x => (z x).2⟩
  exact ⟨b,g,⟨S,h,rfl⟩,fun x => by dsimp only [g]; ring⟩

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
