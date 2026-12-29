import StripCutWordBandEventL2WilsonDispTwistFisherDecrease
/-! A positive probability of a geometric dip forces a large angular cost against the Wilson law. -/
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
namespace Fisher
open Conditional Block
variable {k : ℤ}


variable {μ ν : Measure SU} {r : SU → ℝ}

lemma two_sides (w : ∀ G, 0 ≤ r G) (Q G : SU) :
    (dip r Q).indicator r G ≤ 4 * (decrease r Q G + decrease r Q⁻¹ G) := by
  have a : 0 ≤ decrease r Q G := sq_nonneg _
  have b : 0 ≤ decrease r Q⁻¹ G := sq_nonneg _
  by_cases j : G ∈ dip r Q
  · rw [Set.indicator_of_mem j]
    have t : 4*r (Q*G) < r G ∨ 4*r (Q⁻¹*G) < r G := by
      by_contra! c
      change 16*r (Q*G)*r (Q⁻¹*G) < r G ^ 2 at j
      linarith only [j,mul_le_mul c.1 c.2 (w G) ((w G).trans c.1)]
    unfold decrease at *
    rcases t with t|t
    · linarith only [b,down_bound (w G) (w _) t]
    linarith only [a,down_bound (w G) (w _) t]
  rw [Set.indicator_of_notMem j]
  positivity

theorem score [IsFiniteMeasure μ] (h : Conditional.Comparison μ ν r)
    (w : ∀ G, 0 ≤ r G) (Q : SU) :
    ν.real (dip r Q) ≤ 4 * (down μ r Q + down μ r Q⁻¹) := by
  have s := dip_meas h.meas Q
  have e : Integrable (fun G => decrease r Q G + decrease r Q⁻¹ G) μ :=
    (dec_int h w Q).add (dec_int h w Q⁻¹)
  rw [← h.event s,← integral_indicator s,down,down,← integral_add (dec_int h w Q)
    (dec_int h w Q⁻¹),← integral_const_mul]
  exact integral_mono ((h.mem.integrable (by norm_num)).indicator s) (e.const_mul 4) (two_sides w Q)

end Fisher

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
