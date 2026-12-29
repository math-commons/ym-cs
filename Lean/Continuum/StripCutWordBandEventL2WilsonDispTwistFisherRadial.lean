import StripCutWordBandEventL2WilsonDispTwistFisherLocal
import StripCutWordBandEventL2WilsonDispTwistCondSufficient
/-! Any nonnegative half-trace version gives a valid based-loop version. -/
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

lemma based (x : Plane.Base N) (o : Fin 2) (d : ℕ) :
    Based x (basedStrip x o d) := by
  intro G X
  unfold basedStrip
  split
  · have y : loop (spin N G X) x 1 d = G x * loop X x 1 d * (G x)⁻¹ :=
      loop_gauge _ _ _ _ _
    rw [y]
    group
  exact loop_gauge _ _ _ _ _

lemma radial_lift (g : 0 ≤ β) (b : Measurable q)
    {x : Plane.Base (dim 1 A B)} (e : Based x q) {s : ℝ → ℝ}
    (h : Resolves β k m l (halfTrace ∘ q) s) :
    Resolves β k m l q (s ∘ halfTrace) := by
  letI := law_probability g 0 A B m l
  haveI : IsFiniteMeasure (Conditional.marginal β 0 m l q) := by unfold Conditional.marginal; infer_instance
  obtain ⟨f,d,_⟩ := density_exists g k m l b
  have j (u : ℤ) : Conditional.marginal β u m l (halfTrace ∘ q) =
      (Conditional.marginal β u m l q).map halfTrace := (Measure.map_map continuous_half.measurable b).symm
  have r := h.1
  rw [j,j] at r
  have z := Conditional.sufficient (central g 0 m l b e) (central g k m l b e) d r
  refine ⟨⟨r.meas.comp continuous_half.measurable,d.mem.ae_eq z.symm,?_⟩,fun _ => h.2 _⟩
  intro S a
  exact (integral_congr_ae (ae_restrict_of_ae z)).trans (d.event a)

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
