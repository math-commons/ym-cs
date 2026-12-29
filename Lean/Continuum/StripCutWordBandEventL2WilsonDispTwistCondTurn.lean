import StripCutWordBandEventL2WilsonDispTwistCondChain
import StripCutWordBandEventL2Jensen
import StripCutWordBandEventL2WilsonRectangle
/-! Invariance of the actual one-time probability under each spatial gauge rotation. -/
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

variable {A B : ℕ} {q : SliceSpace A B → SU} {x : Plane.Base (dim 1 A B)}

theorem turn_mark (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (g : Line (dim 1 A B)) (f : SliceTest A B) :
    marked β k (moved (dim 1 A B) g f) m n = marked β k f m n := by
  rw [marked,marked,swap_real p k _ (blank _ _ _),swap_real p k (single A B f),
    ← put,← put,← entry_turn _ _ _ _ _ g]

theorem turn_law (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (g : Line (dim 1 A B)) :
    MeasurePreserving (spin (dim 1 A B) g) (law β k A B m n) (law β k A B m n) := by
  letI := law_probability p k A B m n
  have h : Measurable (spin (dim 1 A B) g) :=
    ((spin_cont _).comp (continuous_const.prodMk continuous_id)).measurable
  refine ⟨h,?_⟩
  ext S s
  rw [Measure.map_apply h s]
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  change (law β k A B m n).real _ = (law β k A B m n).real _
  rw [law_event p k _ _ (h s),law_event p k _ _ s]
  exact turn_mark p k m n g (flag S s)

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
