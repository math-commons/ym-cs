import StripCutWordBandEventL2WilsonDispTwistThermalNormalization
import StripCutWordBandEventL2WilsonDispTwistThermalPatch
/-! A single transfer gate represents all one-layer insertions and all lengths at approximation index j. -/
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

def heat := T.heat (sides (dim 1 A B))

def insertAt (f : SliceTest A B) :=
  T.value (sides (dim 1 A B)) (Cutoff.slice (Line (dim 1 A B)) f)

structure Encodes (β : ℝ) (k : ℤ) (j : ℕ) : Prop where
  partition : ∀ s : ℕ, 0 < s → ((heat T)^s).trace =
    (Bridge.Chart.signedSum β k.natAbs j (dim s A B) : ℂ)
  oneMark : ∀ (m l : ℕ) (f : SliceTest A B),
    trace ((heat T)^(m+1)*(insertAt T f)ᴴ*(heat T)^(l+1)*heat T) =
      measuredCharge β j k.natAbs (wordMask (single A B f) (blank A B 0) m l)

lemma normalized (e : Encodes T β k j) (g : 0 ≤ β) (s : ℕ) :
    0 < ((heat T)^(s+1)).trace.re := by
  rw [e.partition _ (by omega),Complex.ofReal_re]
  exact signed_pos g _ _ _

lemma rotate_insert (f : SliceTest A B) (m l : ℕ) :
    trace ((heat T)^(m+1)*(insertAt T f)ᴴ*(heat T)^(l+1)*heat T) =
      trace ((heat T)^(m+l+3)*insertAt T f) := by
  have h : (insertAt T f).PosSemidef := mask_positive T _
  rw [h.1.eq,Matrix.mul_assoc _ ((heat T)^(l+1)),trace_mul_comm _ ((heat T)^(l+1)*_),
    ← Matrix.mul_assoc,← pow_succ,← pow_add,show l+1+1+(m+1)=m+l+3 by omega]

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
