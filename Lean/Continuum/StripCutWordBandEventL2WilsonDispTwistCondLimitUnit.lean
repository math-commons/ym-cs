import StripCutWordBandEventL2WilsonDispTwistCondFiniteUnit
/-! Pass the unit-defect estimate through the two selected limits at physical separation four. -/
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
namespace Conditional
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {C₀ : ℕ → Law}

def Flat (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ) (ψ φ : ℕ → ℕ) :=
  ∀ i ε, 0 < ε → ∃ᶠ a in atTop, ∃ᶠ t in atTop,
    residual g k α R L P Q Z ψ φ i a t < ε

theorem limiting_defect (w : Scales α R g L ψ φ)
    (d : Unified g k (withUnit (ribbon α R L P Q Z)) heights 0 ψ φ C₀ A₀)
    (f : Flat g k α R L P Q Z ψ φ) (i : ℕ) :
    4 * ((A₀.data 4 (i+1) (i+1)).re - (A₀.data 4 (i+1) 0).re) + 1 ≤ 0 := by
  have x := (same_time w d i (i+1) le_rfl).real
  have y := (same_time w d i 0 (Nat.zero_le _)).real
  have z : Nested (fun _ _ => (-1:ℝ)) (-1:ℝ) :=
    ⟨fun _ => -1,tendsto_const_nhds,.of_forall fun _ => tendsto_const_nhds⟩
  have e := (((x.sub y).scale 4).sub z).positive
  simp only [sub_neg_eq_add] at e
  by_contra! q
  obtain ⟨ε,p,h⟩ := e.mp q
  obtain ⟨a,r,s⟩ := ((f i ε p).and_eventually h).exists
  obtain ⟨t,u,v⟩ := (r.and_eventually s).exists
  exact u.not_ge (v.trans (cutoff_defect w k P Q Z i a t))

end Conditional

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
