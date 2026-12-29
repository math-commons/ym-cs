import StripCutWordBandEventL2WilsonDispTwistBlockAlternatives
/-! The entropy and small-rotation conclusions hold on the same label and at the same cutoffs. -/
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
namespace Block
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {o : Fin 2}
open Conditional
variable {M : ℕ} {u r s : ℝ}

def Joint (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L P Q Z : ℕ → ℝ) (ψ φ : ℕ → ℕ) :=
  ∃ i u C, 0 < u ∧ 0 < C ∧ ∀ o, 0 < Spatial.width P Q i o → ∀ r : ℝ, 0 ≤ r →
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
      AllBlocks g k α R (L (φ a)) P Q Z i (ψ t) o u r ∧
      Lifted g k α R (L (φ a)) P Q Z i (ψ t) o u r ∧
      jumpsAt g k α R (L (φ a)) P Q Z i (ψ t) o u C

theorem combine (w : Scales α R g L ψ φ) (y : 0 < Z i) (p : 0 < c)
    (h : Conditional.Survives g k α R L P Q Z ψ φ i c) :
    Joint g k α R L P Q Z ψ φ := by
  obtain ⟨C,b,j⟩ := reactions w p h y
  refine ⟨i,amplitude c,C,amplitude_pos p,b,?_⟩
  intro o v r l
  filter_upwards [j o v,series w p h y v r] with a e f
  filter_upwards [e,f] with t z q
  exact ⟨q,q.costs (w.beta t) l,z⟩

theorem other_answer (w : Scales α R g L ψ φ) (y : ∀ i, 0 < Z i)
    (d : Original g k (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀)
    (h : ¬ ScalarSpace A₀) : Joint g k α R L P Q Z ψ φ := by
  obtain ⟨i,c,p,b⟩ := Conditional.survives w d h
  exact combine w (y i) p b

theorem joint_excited (w : Scales α R g L ψ φ) (y : ∀ i, 0 < Z i)
    (d : Detection g k α R L P Q Z ψ φ A₀) (h : Excited A₀) :
    Joint g k α R L P Q Z ψ φ := by
  obtain ⟨i,c,p,z⟩ := d.mass.mp h
  apply combine w (y i) p
  filter_upwards [all_lengths w p (often_hit p z)] with a f
  filter_upwards [f] with t e
  exact fun o n l => (e o n l).2

end Block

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
