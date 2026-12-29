import StripCutWordBandEventL2WilsonDispTwistThermalGate
/-! Construct the gate from the unpaired representation of the actual determinant for either sign of the level. -/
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

set_option maxHeartbeats 2200000 in
theorem exists_gate (p : 0 ≤ β) (k : ℤ) (A B j : ℕ) :
    ∃ (J I : Type) (_ : Fintype J) (_ : Fintype I)
      (O : Bridge.Open (SliceSpace A B) (Line (dim 1 A B)) J (upright (dim 1 A B)))
      (T : Gate O I), Encodes T β k j := by
  let D := dim 1 A B
  obtain ⟨J,f,d,b₀,F,h,_⟩ := unpaired (filled (Row D)) k.natAbs
  obtain ⟨I,i,⟨T⟩⟩ := choose_gate (Plane.model (N:=D) p j h)
  refine ⟨J,I,f,i,_,T,?_,?_⟩
  · rintro (_|n) q
    · omega
    obtain ⟨z,t,_⟩ := trace_lower p j k.natAbs (dim (n+1) A B)
    rw [Bridge.Chart.signedSum,t,Complex.ofReal_re,← t,Plane.charged (height A B q) p j h]
    exact T.trace_powers n
  intro m l u
  exact sandwich_identity (N:=dim (size 0 (m+1) (l+1)) A B) (p:=p) (j:=j) (h:=h)
    (stamp A B m l) T (single A B u) (blank A B 0)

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
