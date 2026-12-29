import StripCutWordBandEventL2WilsonFrequent
/-! A degree-one signal along cofinally many fine meshes at cofinally many volumes certifies a nonzero centered state. Any scalar moment table is allowed as well. -/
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
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

def Sometimes (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∃ᶠ a in atTop, ∃ᶠ t in atTop, ∃ s, c ≤ pathSlope g k α R L P Q Z ψ φ i 0 a t s

def PartialSignal (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (i : ℕ) (c : ℝ) :=
  ∃ᶠ a in atTop, ∃ᶠ t in atTop, ∃ s F d, c ≤ pathTable g k α R L P Q Z ψ φ i 0 a t s F d

lemma partial_excited (w : Scales α R g L ψ φ)
    (v : Late g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A Nat.succ)
    (p : 0 < c) (h : PartialSignal g k α R L P Q Z ψ φ i c) :
    Excited A ∧ 4*c ≤ ‖center (origin A (i+1))‖^2 := by
  refine cofinal_excited w v p ?_
  refine (h.and_eventually (sandwich w k P Q Z i 0)).mono fun a y => ?_
  refine (y.1.and_eventually y.2).mono fun t u => ?_
  obtain ⟨s,F,d,q⟩ := u.1
  exact q.trans ((u.2 s).2 F d)

theorem sometimes_excited (w : Scales α R g L ψ φ)
    (v : Late g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A Nat.succ)
    (p : 0 < c) (h : Sometimes g k α R L P Q Z ψ φ i c) :
    Excited A ∧ 16*c^2 ≤ ‖center (origin A (i+1))‖^2 := by
  have j : PartialSignal g k α R L P Q Z ψ φ i (4*c^2) := by
    refine (h.and_eventually (sandwich w k P Q Z i 0)).mono fun a y => ?_
    refine (y.1.and_eventually y.2).mono fun t u => ?_
    obtain ⟨s,q⟩ := u.1
    exact ⟨s,_,_,(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le q 2)
      (by norm_num : (0:ℝ) ≤ 4)).trans (u.2 s).1⟩
  obtain ⟨e,d⟩ := partial_excited w v (by positivity) j
  exact ⟨e,by linarith only [d]⟩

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
