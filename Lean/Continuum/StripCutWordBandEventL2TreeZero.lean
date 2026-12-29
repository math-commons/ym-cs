import StripCutWordBandEventL2Blind
import StripCutWordBandEventL2Gauge
/-! Any spatial comparison using only forest edges has exactly zero signed response. This does not assume gauge invariance of either mask. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

theorem tree_zero (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) {E : Finset (Plane.Edge (dim 1 A B))}
    (h : TreeSet (dim 1 A B) E) {f : SliceTest A B} (a : Uses (dim 1 A B) E f) :
    slopeAt β k u (m+2*r*s) s r (single A B f) = 0 := by
  let w := averaged (dim 1 A B) f
  have b : slopeAt β k u (m+2*r*s) s r (single A B w) =
      slopeAt β k u (m+2*r*s) s r (single A B f) := by
    rw [← put,← put]
    exact slope_average p k _ _ _ _ _ _ _
  let ρ := baseLaw β k A B m s r
  let ν := change β k u m s r
  have d : Valid ρ ν := (finite p k u m r z).1
  rw [← b,reads p k u _ m r z]
  change (∫ x, w.f x * ν.rnDeriv ρ x ∂ρ) = 0
  have q : w.f = fun _ => w.f 1 := funext (constant_average h a)
  rw [q,integral_const_mul,d.zero,mul_zero]

theorem one_link (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (m r : ℕ) (z : 0 < s) (j : Plane.Edge (dim 1 A B))
    (d : src j ≠ dst j) (f : Mask SU) :
    slopeAt β k u (m+2*r*s) s r
      (single A B (f.pull (p := fun x => x j) (measurable_pi_apply j))) = 0 := by
  refine tree_zero p k u m r z (TreeSet.add j .empty d (Or.inl ?_)) ?_
  · simp [Fresh]
  intro x y a
  exact congrArg f.f (a j (mem_insert_self _ _))

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
