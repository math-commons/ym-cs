import StripCutWordBandEventL2WilsonDispMoveIndicator
/-! At a hit the rescaled deficit is bounded with uniformly positive probability for every admissible length and both directions. -/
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
namespace Spatial
open Rigid Rectangle
variable {β : ℝ} {A B : ℕ}

open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

lemma probe_probability (w : Scales α R g L ψ φ) (k : ℤ) (a t : ℕ) (o : Fin 2) (d : ℕ) :
    IsProbabilityMeasure (probeLaw g k α R L ψ φ a t o d) := by
  let μ := spatialLaw g k α R (L (φ a)) 0 (ψ t)
  letI : IsProbabilityMeasure μ := law_probability (w.beta t) k _ _ _ _
  exact Measure.isProbabilityMeasure_map (μ:=μ) (strip_cont _ _ _).measurable.aemeasurable

theorem all_lengths (w : Scales α R g L ψ φ) (p : 0 < c)
    (h : Hit g k α R L P Q Z ψ φ i c) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ (o : Fin 2) (d : ℕ), 2*d ≤ 3*ticksAt α R (Z i) (ψ t) →
      16*c^2 ≤ response (probeLaw g k α R L ψ φ a t o d) (edgeScale α R P Q i (ψ t) o) ∧
      8*c^2 ≤ (probeLaw g k α R L ψ φ a t o d).real
        (cap (edgeScale α R P Q i (ψ t) o) (-16*Real.log (8*c^2))) := by
  filter_upwards [h,slope_loss w k P Q Z i 0,fixed w k P Q Z i] with a u v z
  filter_upwards [u,v,z] with t b e j
  intro o d l
  haveI := probe_probability w k a t o d
  obtain ⟨s,y⟩ := b
  have q := (e s).trans (j o d l)
  norm_num at q
  have m : 16*c^2 ≤ response (probeLaw g k α R L ψ φ a t o d) (edgeScale α R P Q i (ψ t) o) := by
    linarith only [pow_le_pow_left₀ p.le y 2,q]
  exact ⟨m,profile_cap p m⟩

end Spatial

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
