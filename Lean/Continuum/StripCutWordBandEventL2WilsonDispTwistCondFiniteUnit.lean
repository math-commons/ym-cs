import StripCutWordBandEventL2WilsonDispTwistCondCorners
import StripCutWordBandEventL2WilsonDispTwistOscillation
/-! The reflected defect against half the unit is controlled by a single equal-time second moment. -/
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

lemma finite_defect {A B : ℕ} (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (f : SliceTest A B) :
    4 * ((entryWord β k (single A B f) (single A B f) m n).re - marked β k f m n) + 1 ≤
      ∫ X, (2*f.f X - 1)^2 ∂law β k A B m n := by
  haveI := law_probability p k A B m n
  have h := (Event.sandwich p k f m n).2.1
  rw [on_slice p] at h
  simp only [Mask.mul,← sq] at h
  rw [on_slice p]
  simp only [sub_eq_add_neg,affine_second]
  linarith only [h]

theorem cutoff_defect (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i a t : ℕ) :
    let V := ribbon α R L P Q Z
    4 * ((finiteRead g k V ψ φ i (i+1) a t).re - (finiteRead g k V ψ φ i 0 a t).re) + 1 ≤
      residual g k α R L P Q Z ψ φ i a t := by
  intro V
  rw [(corners g k V ψ φ i a t).1,(corners g k V ψ φ i a t).2]
  exact finite_defect (w.beta t) k _ _ _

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
