import StripCutWordBandEventL2WilsonCoordinate
/-! For equal traces, the difference A minus the inverse of B intertwines A and B. Normalize a nonzero difference without any eigenvector choices. -/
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

open Matrix

lemma intertwine (A B : SU) (e : halfTrace A = halfTrace B) :
    (A.val - (B⁻¹).val)*A.val = B.val*(A.val - (B⁻¹).val) := by
  have h : A.val.trace.re = B.val.trace.re := by unfold halfTrace at e; linarith
  have q : (A⁻¹).val + A.val = (B⁻¹).val + B.val := by
    rw [trace_scalar,trace_scalar,h]
  have y : A.val - (B⁻¹).val = B.val - (A⁻¹).val := by
    rw [sub_eq_sub_iff_add_eq_add]
    rw [add_comm A.val,add_comm B.val]
    exact q
  calc
    _ = (B.val - (A⁻¹).val)*A.val := by rw [y]
    _ = _ := by rw [Matrix.sub_mul,Matrix.mul_sub,Torus.inv_mul,Torus.mul_inv]

lemma difference_form (A B : SU) :
    pairQ (A.val 0 0-B.val 0 0,A.val 0 1-B.val 0 1) = A.val - B.val := by
  change pairQ ((A.val 0 0,A.val 0 1)-(B.val 0 0,B.val 0 1)) = _
  rw [map_sub,pair_recovers,pair_recovers]

theorem nonzero_case (A B : SU) (e : halfTrace A = halfTrace B) (n : A ≠ B⁻¹) :
    ∃ g : SU, g*A = B*g := by
  let z := (A.val 0 0-(B⁻¹).val 0 0,A.val 0 1-(B⁻¹).val 0 1)
  have d : pairQ z = A.val - (B⁻¹).val := difference_form _ _
  have y : z ≠ 0 := by
    intro h
    rw [h,map_zero] at d
    exact n (Subtype.ext (sub_eq_zero.mp d.symm))
  let g : SU := ⟨_,pair_normalize (pair_form z) (pair_pos y)⟩
  refine ⟨g,Subtype.ext ?_⟩
  change g.val * A.val = B.val * g.val
  dsimp only [g]
  rw [Matrix.smul_mul,Matrix.mul_smul,d,intertwine A B e]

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
