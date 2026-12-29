import StripCutWordBandEventL2WilsonDispTwistThermalPersistent
/-! A drop on the original lattice forces every sufficiently fine positive gate to change by a fixed amount. -/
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
namespace Thermal
open Conditional Block Fisher
variable {k : ℤ}

variable {A B l : ℕ}
open Matrix
open scoped Matrix.Norms.Operator
attribute [local instance] YMCS.Torus.Bridge.Strip.mENorm
variable [Fintype I] {O : Bridge.Open (SliceSpace A B) (Line (dim 1 A B)) J (upright (dim 1 A B))}
  (T : Gate O I)
variable {q : SliceSpace A B → SU} {V : SU} {u : ℝ}
variable {p : ℕ → Site (Conditional.box A B m l) × Axis}

theorem contrast_gate (e : Encodes T β k j) (g : 0 ≤ β) (b : Measurable q)
    (s : Simple p d) (t : mobile p d (Conditional.readout m l q))
    (z : Drop β k m l b d n V u j) :
    u/8 ≤ Fisher.cost (lift T m l) (bend p V d) := by
  have c := Fisher.contrast (good T e g m l) (preserve_bend s V)
    (show Measurable (fun U => profile n (Conditional.readout m l q U)) from
      (profile_cont n).measurable.comp (readout_meas m l b))
    (fun _ => (exp_pos _).le) (fun _ => profile_le _ _)
  unfold mobile at t
  simp only [t] at c
  have a := mask_eq T e b m l n 1
  simp only [one_mul] at a
  rw [a,mask_eq T e b m l n (V^d)] at c
  linarith only [c,z.1,z.2]

end Thermal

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
