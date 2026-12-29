import StripCutWordBandEventL2WilsonDispTwistFisherProjection
/-! One-sided square-root loss is always integrable even without a global translation bound. -/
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

def decrease (r : SU → ℝ) (Q G : SU) :=
  (max (√(r G) - √(r (Q*G))) 0)^2

def down (μ : Measure SU) (r : SU → ℝ) (Q : SU) :=
  ∫ G, decrease r Q G ∂μ

lemma dec_int [IsFiniteMeasure μ] (h : Conditional.Comparison μ ν r)
    (w : ∀ G, 0 ≤ r G) (Q : SU) : Integrable (decrease r Q) μ := by
  have e : Measurable (fun G => r (Q*G)) := h.meas.comp (measurable_const.mul measurable_id)
  have c : Measurable (decrease r Q) :=
    (((h.meas.sqrt.sub e.sqrt).max measurable_const).pow_const 2)
  refine (h.mem.integrable (by norm_num)).mono' c.aestronglyMeasurable (.of_forall fun G => ?_)
  rw [decrease,Real.norm_of_nonneg (sq_nonneg _)]
  refine le_trans (pow_le_pow_left₀ (le_max_right _ _) ?_ 2) (Real.sq_sqrt (w G)).le
  exact max_le (sub_le_self _ (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)

lemma down_bound {x y : ℝ} (a : 0 ≤ x) (b : 0 ≤ y) (c : 4*y < x) :
    x ≤ 4 * (max (√x-√y) 0)^2 := by
  have e : 2 * √y ≤ √x := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    linarith only [Real.sq_sqrt a,Real.sq_sqrt b,c]
  have q : √x ≤ 2 * max (√x-√y) 0 := by linarith only [e,le_max_left (√x-√y) 0]
  linarith only [pow_le_pow_left₀ (Real.sqrt_nonneg _) q 2,Real.sq_sqrt a]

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
