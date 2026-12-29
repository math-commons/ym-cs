import StripCutWordBandEventL2WilsonDispTwistFisherForced
import StripCutWordBandEventL2WilsonDispTwistFisherLawCost
/-! On a single based loop the necessary curvature is a three-value integral on SU(2). -/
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

variable {A B l : ℕ} {q : SliceSpace A B → SU} {r : SU → ℝ}
variable {p : ℕ → Site (Conditional.box A B m l) × Axis} {V : SU}

def penaltyAt (μ : Measure SU) (r : SU → ℝ) (Q : SU) :=
  ∫ G, shortfall (r G) (r (Q*G)) (r (Q⁻¹*G)) ∂μ

theorem identify (g : 0 ≤ β) (b : Measurable q) (z : Measurable r)
    (t : mobile p d (Conditional.readout m l q)) (V : SU) :
    deficitAt β (r ∘ Conditional.readout m l q) p d V =
      penaltyAt (Conditional.marginal β 0 m l q) r (V^d) := by
  have f (Q : SU) : Measurable (fun G => √(r (Q*G))) :=
    (z.comp (measurable_const.mul measurable_id)).sqrt
  have w : Measurable (fun G => shortfall (r G) (r (V^d*G)) (r ((V^d)⁻¹*G))) :=
    (z.sub ((f _).mul (f _))).max measurable_const
  rw [penaltyAt,Conditional.reference g m l b,integral_map (readout_meas m l b).aemeasurable
    w.aestronglyMeasurable]
  unfold mobile at t
  simp only [deficitAt,curvature,comp_apply,t,inv_pow]

lemma identity_zero (μ : Measure SU) (w : ∀ G, 0 ≤ r G) :
    penaltyAt μ r 1 = 0 := by
  simp only [penaltyAt,shortfall,inv_one,one_mul,← sq,Real.sq_sqrt (w _),sub_self,max_self,
    integral_zero]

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
