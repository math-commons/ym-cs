import StripCutWordBandEventL2Bounded
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
/-! Truncate a real density on increasing sublevel sets. Its bounded truncation pairs with it exactly as a square. -/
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

def window (w : X → ℝ) (n : ℕ) := {x | |w x| ≤ (n:ℝ)+1}

lemma covering (ρ : Measure X) (h : Measurable w) : AECover ρ atTop (window w) := by
  refine ⟨.of_forall fun x => ?_,fun n => measurableSet_le (show Measurable (fun x => |w x|) from by simpa only [Real.norm_eq_abs] using h.norm) measurable_const⟩
  obtain ⟨n,p⟩ := exists_nat_gt |w x|
  filter_upwards [eventually_ge_atTop n] with j b
  exact (p.le.trans (Nat.cast_le.mpr b)).trans (le_add_of_nonneg_right zero_le_one)

omit [MeasurableSpace X] in
lemma window_bound (w : X → ℝ) (n : ℕ) (x : X) :
    |(window w n).indicator w x| ≤ (n:ℝ)+1 := by
  by_cases e : x ∈ window w n
  · rw [Set.indicator_of_mem e]
    exact e
  rw [Set.indicator_of_notMem e,abs_zero]
  positivity

lemma truncated_int (a : Integrable w ρ) (h : Measurable w) (n : ℕ) :
    IntegrableOn (fun x => w x ^ 2) (window w n) ρ := by
  let S := window w n
  have b := (covering ρ h).measurableSet n
  have q : Integrable (fun x => S.indicator w x*w x) ρ :=
    a.bdd_smul ((n:ℝ)+1) (h.indicator b).aestronglyMeasurable
      (.of_forall fun x => by rw [Real.norm_eq_abs]; exact window_bound w n x)
  rw [← integrable_indicator_iff b]
  exact q.congr (.of_forall fun x => by
    by_cases e : x ∈ window w n <;> simp [e,S,sq])

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
