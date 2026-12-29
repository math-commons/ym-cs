import StripCutWordBandEventL2Pairing
import StripCutWordBandEventL2Factor
/-! An observation dominates another whenever every orbit-averaged test of the latter can be read through it. -/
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

variable {N : Shape} {Z : Type} [MeasurableSpace Z]

theorem Reynolds.compare {ρ : Measure (Links N)} {ν : SignedMeasure (Links N)}
    (e : Reynolds N ρ ν) {v : Links N → Y} {u : Links N → Z}
    (a : Measurable v) (b : Measurable u)
    (l : ∀ f : Mask Y, ∃ g : Mask Z,
      (g.pull b).f = (averaged N (f.pull a)).f) :
    seen ρ ν v ≤ seen ρ ν u := by
  have d := e.valid
  have q := (d.project a).1
  have t := (d.project b).1
  have p : 0 ≤ seen ρ ν u := information_nn _ _
  apply (q.iff p).mp
  intro f
  obtain ⟨g,h⟩ := l f
  have x := t.bound g
  rw [d.transfer b,spread_map ρ b,h,e.same] at x
  rw [d.transfer a,spread_map ρ a]
  exact x.trans (mul_le_mul_of_nonneg_right (e.less _) p)

theorem Reynolds.equivalent {ρ : Measure (Links N)} {ν : SignedMeasure (Links N)}
    (e : Reynolds N ρ ν) {v : Links N → Y} {j : Y → Z}
    (a : Measurable v) (b : Measurable j)
    (l : ∀ f : Mask Y, ∃ g : Mask Z,
      (g.pull (b.comp a)).f = (averaged N (f.pull a)).f) :
    seen ρ ν (j ∘ v) = seen ρ ν v :=
  le_antisymm (e.valid.process a b) (e.compare a (b.comp a) l)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
