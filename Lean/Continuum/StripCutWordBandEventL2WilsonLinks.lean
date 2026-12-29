import StripCutWordBandEventL2WilsonCoordinates
import StripCutWordBandEventL2WilsonPhysical
/-! The real and imaginary matrix entries on the finite slice give a separating polynomial test. The comparison uses all links. -/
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
variable {μ₀ : Measure (Links N)} {ν₀ : SignedMeasure (Links N)}

abbrev Index (N : Shape) := Plane.Edge N × Color × Color × Bool

def entry (N : Shape) (i : Index N) : C(Links N,ℝ) :=
  if i.2.2.2 then
    ⟨fun u => ((u i.1).val i.2.1 i.2.2.1).im, Complex.continuous_im.comp
      ((continuous_apply_apply i.2.1 i.2.2.1).comp (continuous_apply i.1).subtype_val)⟩
  else
    ⟨fun u => ((u i.1).val i.2.1 i.2.2.1).re, Complex.continuous_re.comp
      ((continuous_apply_apply i.2.1 i.2.2.1).comp (continuous_apply i.1).subtype_val)⟩

lemma separates_entry (N : Shape) : Separates (entry N) := by
  intro x y h
  funext i
  apply Subtype.ext
  apply Matrix.ext
  intro j k
  apply Complex.ext
  · exact h (i,j,k,false)
  · exact h (i,j,k,true)

theorem links_sup (e : Valid μ₀ ν₀) :
    IsLUB (Set.range fun p => gain μ₀ ν₀ (poly (entry N) p)) (value μ₀ ν₀) := by
  letI := e.prob
  exact poly_sup (separates_entry N) e

theorem links_upper (e : Valid μ₀ ν₀) :
    value μ₀ ν₀ ≤ c ↔ ∀ p, gain μ₀ ν₀ (poly (entry N) p) ≤ c := by
  letI := e.prob
  exact all_tests e (poly_near (separates_entry N))

theorem links_lower (e : Valid μ₀ ν₀) :
    c < value μ₀ ν₀ ↔ ∃ p, c < gain μ₀ ν₀ (poly (entry N) p) := by
  letI := e.prob
  exact witness e (poly_near (separates_entry N))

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
