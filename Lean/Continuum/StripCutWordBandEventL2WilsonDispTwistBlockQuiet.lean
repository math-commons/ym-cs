import StripCutWordBandEventL2WilsonDispTwistBlockRotated
import StripCutWordBandEventL2WilsonDispTwistBlockGridSize
/-! Uniform two-sided escape of the bounded test at an angular distance of order one over the square root of the perimeter. -/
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

variable {L M : ℕ} {u B : ℝ} {μ : Measure SU} [IsProbabilityMeasure μ]

lemma choose_grid (p : 0 < u) :
    ∃ L : ℕ, 0 < L ∧ 2 < (L:ℝ)*(u/2) ∧ ∃ B : ℝ, 0 < B ∧ exp (-(B/16)) ≤ u/4 := by
  obtain ⟨L,h⟩ := exists_nat_gt (2/(u/2))
  have l : (0:ℝ) < L := (by positivity : (0:ℝ) < 2/(u/2)).trans h
  refine ⟨L,by exact_mod_cast l,(div_lt_iff₀ (by positivity : 0 < u/2)).mp h,
    max 1 (-16*Real.log (u/4)),lt_of_lt_of_le one_pos (le_max_left _ _),?_⟩
  refine le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_log (by positivity : 0 < u/4)).le
  linarith only [le_max_right (1:ℝ) (-16*Real.log (u/4))]

theorem quiet (p : 0 < u) :
    ∃ C > 0, ∃ b : ℝ, ∀ n : ℕ, b ≤ √(n:ℝ) →
    ∀ μ : Measure SU, IsProbabilityMeasure μ → ∃ Q : SU,
      Q ∈ nearId ∧ (n:ℝ)*(1-halfTrace Q) ≤ C ∧
      movedMean μ n Q⁻¹ + movedMean μ n Q ≤ u := by
  obtain ⟨L,l,z,B,y,w⟩ := choose_grid p
  refine ⟨(16*√B)^2 * (L:ℝ)^2,by positivity,32*√B*L,?_⟩
  intro n h μ a
  obtain ⟨m,t,q,j⟩ := fit l y h
  have e : L ≤ m := by omega
  obtain ⟨i,d⟩ := light_pair μ e q z
  obtain ⟨g,b⟩ := grid_small e t i
  refine ⟨_,g,tiny_bound j b,?_⟩
  letI := Measure.isProbabilityMeasure_map (μ:=μ) measurable_inv.aemeasurable
  rw [flipped μ n (point3 (grid e i))]
  linarith only [rotated_upper μ n B (grid e i),rotated_upper (μ.map Inv.inv) n B (grid e i),d,w]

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
