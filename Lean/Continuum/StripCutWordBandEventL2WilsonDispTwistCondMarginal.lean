import StripCutWordBandEventL2WilsonDispTwistCondCompare
import StripCutWordBandEventL2WilsonDispTwistCondRead
import StripCutWordBandEventL2WilsonDispTwistCondResidual
/-! The physical law of any single-slice observable has a genuine square-integrable density. -/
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

variable {A B : ℕ} {q : SliceSpace A B → Y}
def readout (m n : ℕ) (q : SliceSpace A B → Y) := q ∘ atSlice A B m n
def marginal (β : ℝ) (k : ℤ) (m n : ℕ) (q : SliceSpace A B → Y) := (law β k A B m n).map q

lemma readout_meas (m n : ℕ) (hq : Measurable q) : Measurable (readout m n q) :=
  hq.comp (slice_cont _ _ _ _).measurable

lemma reference (p : 0 ≤ β) (m n : ℕ) (hq : Measurable q) :
    marginal β 0 m n q = (pureLaw (box A B m n) β).map (readout m n q) := by
  letI := law_probability p 0 A B m n
  ext S s
  rw [marginal,Measure.map_apply hq s,Measure.map_apply (readout_meas m n hq) s]
  exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    (pure_slice p m n (hq s)).symm

theorem density_exists (p : 0 ≤ β) (k : ℤ) (m n : ℕ) (hq : Measurable q) :
    ∃ r, Comparison (marginal β 0 m n q) (marginal β k m n q) r ∧
      ratioAt β k (readout m n q) = r ∘ readout m n q := by
  obtain ⟨r,u,e⟩ := factor β k (readout m n q)
  have t := readout_meas m n hq
  rw [reference p m n hq]
  refine ⟨r,⟨u,?_,?_⟩,e⟩
  · rw [memLp_map_measure_iff u.aestronglyMeasurable t.aemeasurable,← e]
    exact ratio_mem _ _ _
  · intro S s
    rw [setIntegral_map s u.aestronglyMeasurable t.aemeasurable]
    change (∫ x in readout m n q ⁻¹' S, (r ∘ readout m n q) x ∂_) = _
    rw [← e,ratio_value β k t s,marginal,Measure.real,Measure.map_apply hq s]
    exact tilted_slice p k m n (hq s)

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
