import StripCutWordBandEventL2WilsonDispTwistFisherMass
/-! The exact event of a likelihood drop is already visible on the based holonomy alone. -/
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

def dip (r : SU → ℝ) (Q : SU) :=
  {G : SU | 16*r (Q*G)*r (Q⁻¹*G) < r G ^ 2}

lemma dip_meas (b : Measurable r) (Q : SU) : MeasurableSet (dip r Q) :=
  measurableSet_lt ((measurable_const.mul (b.comp (measurable_const.mul measurable_id))).mul
    (b.comp (measurable_const.mul measurable_id))) (b.pow_const 2)

lemma exact_set (w : mobile p d (Conditional.readout m l q)) (V : SU) :
    lossSet (r ∘ Conditional.readout m l q) p d V = Conditional.readout m l q ⁻¹' dip r (V^d) := by
  ext U
  unfold mobile at w
  simp only [lossSet,dip,Set.mem_setOf_eq,Set.mem_preimage,comp_apply,w,inv_pow]

theorem projected (g : 0 ≤ β) (b : Measurable q)
    (h : Conditional.Comparison (Conditional.marginal β 0 m l q) (Conditional.marginal β k m l q) r)
    (w : mobile p d (Conditional.readout m l q)) (V : SU) :
    lost β (r ∘ Conditional.readout m l q) p d V = (Conditional.marginal β k m l q).real (dip r (V^d)) := by
  have e := h.event (dip_meas h.meas (V^d))
  rw [Conditional.reference g m l b,setIntegral_map (dip_meas h.meas _) h.meas.aestronglyMeasurable
    (readout_meas m l b).aemeasurable,
    pure_integral β ((readout_meas m l b) (dip_meas h.meas _))] at e
  rw [lost,exact_set w]
  exact e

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
