import StripCutWordBandEventL2WilsonDispTwistFisherParabola
/-! Half trace cancels the first-order angular change, including at the endpoints. -/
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


variable {r E : ℝ → ℝ} {μ : Measure SU}

lemma envelope (Q G : SU) (p : ∀ x, 0 ≤ r x) (h : Supports r E (halfTrace G)) :
    shortfall (r (halfTrace G)) (r (halfTrace (Q*G))) (r (halfTrace (Q⁻¹*G))) ≤
      (1-halfTrace Q)*E (halfTrace G) := by
  obtain ⟨e,v,b,l,c,t⟩ := h
  have f := gm (p _) (p _) (t _ (half_bounds (Q*G))) (t _ (half_bounds (Q⁻¹*G))) (p _)
  have j := displacement Q⁻¹ G
  rw [trace_inv] at j
  have a := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds Q))
  have z := mul_nonneg (p (halfTrace G)) l
  refine max_le ?_ (mul_nonneg a e)
  linarith only [f,mul_le_mul_of_nonneg_left c a,
    mul_le_mul_of_nonneg_left (displacement Q G) z,mul_le_mul_of_nonneg_left j z,
    congrArg (fun x => r (halfTrace G)*v*x) (trace_pair Q G)]

theorem average_bound (p : ∀ x, 0 ≤ r x) (h : Measurable r)
    (w : ∀ᵐ G ∂μ, Supports r E (halfTrace G)) (b : Integrable (E ∘ halfTrace) μ) (Q : SU) :
    penaltyAt μ (r ∘ halfTrace) Q ≤ (1-halfTrace Q) * ∫ G, E (halfTrace G) ∂μ := by
  have f (V : SU) : Measurable (fun G => √(r (halfTrace (V*G)))) :=
    ((h.comp continuous_half.measurable).comp (measurable_const.mul measurable_id)).sqrt
  let k := fun G => shortfall (r (halfTrace G)) (r (halfTrace (Q*G))) (r (halfTrace (Q⁻¹*G)))
  have j : Measurable k :=
    ((h.comp continuous_half.measurable).sub ((f _).mul (f _))).max measurable_const
  have t := b.const_mul (1-halfTrace Q)
  have z : k ≤ᵐ[μ] (fun G => (1-halfTrace Q)*E (halfTrace G)) :=
    w.mono (fun G g => envelope Q G p g)
  have i := t.mono' (f:=k) j.aestronglyMeasurable (z.mono fun G g => by
    rw [Real.norm_of_nonneg (show 0 ≤ k G from le_max_right _ _)]
    exact g)
  rw [← integral_const_mul]
  exact integral_mono_ae i t z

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
