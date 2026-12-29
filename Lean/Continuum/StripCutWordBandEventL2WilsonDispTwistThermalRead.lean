import StripCutWordBandEventL2WilsonDispTwistThermalGate
/-! The mask expectation of a positive transfer density equals the real part of the signed ratio. -/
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

def sliceDensity (m l : ℕ) : Layer A B → ℝ := patch T (sides (dim 1 A B)) (m+l+3)

def lift (m l : ℕ) := sliceDensity T m l ∘ locate A B m l

lemma lift_cont (m l : ℕ) : Continuous (lift T m l) :=
  (patch_cont T _).comp (locate_cont _ _ _ _)

theorem evaluates (e : Encodes T β k j) (f : SliceTest A B) (m l : ℕ) :
    (∫ z, f.f (z.1 0) * sliceDensity T m l z ∂initial A B) = approxMark β k j f m l := by
  have h := observe (ξ:=sides (dim 1 A B)) T (m+l+3) (Cutoff.slice (Line (dim 1 A B)) f)
  refine h.trans ?_
  change ((heat T)^(m+l+3) * insertAt T f).trace.re / ((heat T)^(m+l+3+1)).trace.re = _
  rw [approxMark,approxWord,← e.oneMark,rotate_insert,e.partition _ (by omega),
    show m+l+3+1 = size 0 (m+1) (l+1) by unfold size; omega,Complex.ofReal_re]
  by_cases q : k < 0 <;> simp [orient,q,div_eq_mul_inv,← Complex.ofReal_inv]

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
