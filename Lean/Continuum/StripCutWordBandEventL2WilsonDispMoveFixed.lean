import StripCutWordBandEventL2WilsonDispMoveRails
import StripCutWordBandEventL2WilsonDispMovePinned
/-! Both strip directions at a fixed base and all prescribed lengths in range simultaneously bound the damping. -/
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

def width (P Q : ℕ → ℝ) (i : ℕ) (o : Fin 2) := if o = 0 then P i else Q i

def edgeScale (α : ℕ → ℝ) (R : ℝ) (P Q : ℕ → ℝ) (i t : ℕ) (o : Fin 2) :=
  2 * ticksAt α R (width P Q i o) t

def probeLaw (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R : ℝ) (L : ℕ → ℝ)
    (ψ φ : ℕ → ℕ) (a t : ℕ) (o : Fin 2) (d : ℕ) :=
  stripLaw g k α R (L (φ a)) (ψ t) (0,0) o d

theorem fixed (w : Scales α R g L ψ φ) (k : ℤ) (P Q Z : ℕ → ℝ) (i : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ (o : Fin 2) (d : ℕ), 2*d ≤ 3*ticksAt α R (Z i) (ψ t) →
      laplaceAt g k α R L P Q Z ψ φ i a t ≤
        response (probeLaw g k α R L ψ φ a t o d) (edgeScale α R P Q i (ψ t) o) := by
  filter_upwards [less_ticks w (P i),less_ticks w (Q i)] with a x y
  filter_upwards [x,y] with t p q
  intro o d u
  let N := spatialShape α R (L (φ a)) (ψ t)
  let μ := spatialLaw g k α R (L (φ a)) 0 (ψ t)
  letI : IsProbabilityMeasure μ := law_probability (w.beta t) k _ _ _ _
  have e : ticksAt α R (P i) (ψ t) < (N 0).val := p.trans_le (le_max_right 1 _)
  have f : ticksAt α R (Q i) (ψ t) < (N 1).val := q.trans_le (le_max_right 1 _)
  have v := rails (μ₀:=μ) (N:=N) (0,0) (positive_ticks _ _ _ _) e
    (positive_ticks _ _ _ _) f u
  unfold probeLaw
  fin_cases o
  · obtain ⟨z,h⟩ := v.1
    rw [same_base w k a t (0,0) z]
    exact h
  obtain ⟨z,h⟩ := v.2
  rw [same_base w k a t (0,0) z]
  exact h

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
