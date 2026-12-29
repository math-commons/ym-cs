import StripCutWordBandEventL2WilsonCovariance
/-! The SU(2) two-trace identity rewrites a product at the common base as two joined paths, with one orientation reversed. -/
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

lemma trace_pair (A B : SU) :
    2 * halfTrace A * halfTrace B = halfTrace (A⁻¹ * B) + halfTrace (A * B) := by
  have q := congrArg (fun M : Torus.Block => (M*B.val).trace.re) (trace_scalar A)
  rw [Matrix.add_mul,Matrix.trace_add,Complex.add_re,smul_mul_assoc,one_mul,
    Matrix.trace_smul,Complex.real_smul] at q
  simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] at q
  change 2 * (A.val.trace.re / 2) * (B.val.trace.re / 2) =
    ((A⁻¹).val*B.val).trace.re / 2 + (A.val*B.val).trace.re / 2
  linarith only [q]

lemma ramp_pair (L K : C(Links N,SU)) (x : Links N) :
    (ramp L).f x * (ramp K).f x =
      (1+halfTrace (L x)+halfTrace (K x))/4 +
      (halfTrace ((L x)⁻¹*K x)+halfTrace (L x*K x))/8 := by
  dsimp only [ramp]
  rw [← trace_pair]
  ring

theorem join_based {x : Plane.Base N} {L K : C(Links N,SU)}
    (a : Based x L) (b : Based x K) :
    Based x (fun u => L u * K u) ∧ Based x (fun u => (L u)⁻¹ * K u) := by
  constructor <;> intro g u <;> simp only [a g u,b g u] <;> group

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
