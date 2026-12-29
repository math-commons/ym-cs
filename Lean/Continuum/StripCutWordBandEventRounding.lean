import StripCutWordBandEventAverage
/-! A maximizing invariant mask can be thresholded at one half without changing its value, including at ties. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

def Observable (N : Shape) (b : Mask (Links N)) := Binary b ∧ FixedMask N b

lemma split_fixed (f : Mask (Links N)) (a : FixedMask N f) :
    ∃ b g : Mask (Links N), Observable N b ∧ ∀ x, 2*f.f x = b.f x + g.f x := by
  let S := {x : Links N | 1/2 ≤ f.f x}
  have h : MeasurableSet S := measurableSet_le measurable_const f.meas
  let b := flag S h
  have y : FixedMask N b := by
    intro g x
    simp only [b,flag,Set.indicator,S,Set.mem_setOf_eq,a g x]
  have z (x : Links N) : 0 ≤ 2*f.f x-b.f x ∧ 2*f.f x-b.f x ≤ 1 := by
    by_cases e : x ∈ S
    · simp only [b,flag,Set.indicator_of_mem e]
      change 1/2 ≤ f.f x at e
      constructor <;> linarith only [e,f.hi x]
    simp only [b,flag,Set.indicator_of_notMem e]
    change ¬ 1/2 ≤ f.f x at e
    constructor <;> linarith only [e,f.pos x]
  let g : Mask (Links N) := ⟨fun x => 2*f.f x-b.f x,(measurable_const.mul f.meas).sub b.meas,
    fun x => (z x).1,fun x => (z x).2⟩
  exact ⟨b,g,⟨⟨S,h,rfl⟩,y⟩,fun x => by dsimp only [g]; ring⟩

lemma extremal_flag {L : Mask (Links N) → ℝ} {f : Mask (Links N)}
    (a : FixedMask N f) (y : Midpoint L) (u : ∀ g, |L g| ≤ |L f|) :
    ∃ b, Observable N b ∧ L b = L f := by
  obtain ⟨b,g,h,e⟩ := split_fixed f a
  refine ⟨b,h,?_⟩
  have c := y f b g e
  have d := abs_le.mp (u b)
  have v := abs_le.mp (u g)
  rcases le_total 0 (L f) with l|l
  · rw [abs_of_nonneg l] at d v
    linarith
  rw [abs_of_nonpos l] at d v
  linarith

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
