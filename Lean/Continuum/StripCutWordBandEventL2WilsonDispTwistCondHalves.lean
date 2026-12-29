import StripCutWordBandEventL2WilsonDispTwistCondLimitUnit
/-! The reconstructed diagonal and unit entry control the actual norm of the difference vector. -/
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
namespace Conditional
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {C₀ : ℕ → Law}
open scoped NNReal InnerProductSpace

def two (A : Law) (i : ℕ) : Point A := ⟨i,2,by norm_num⟩

lemma send (A : Law) (i : ℕ) : T 2 (origin A i) = state (two A i) := by
  rw [at_time 2 (by norm_num)]
  simp [two]

lemma unit_defect (A : Law) (e : ‖origin A 0‖ = 1)
    (v : ∀ s, T s (origin A 0) = origin A 0) (i : ℕ) :
    ‖(2:ℂ) • state (two A i) - state (two A 0)‖^2 =
      4 * ((A.data 4 i i).re - (A.data 4 i 0).re) + 1 := by
  have b : ‖state (two A 0)‖ = 1 := by rw [← send,v,e]
  rw [norm_sub_sq (𝕜:=ℂ),b,norm_smul,mul_pow,state_energy,inner_smul_left,correlation]
  norm_num [two,show (2:ℝ)+2 = 4 by norm_num]
  ring

theorem half_origin (A : Law) (e : ‖origin A 0‖ = 1)
    (v : ∀ s, T s (origin A 0) = origin A 0) (i : ℕ)
    (b : 4 * ((A.data 4 i i).re - (A.data 4 i 0).re) + 1 ≤ 0) :
    origin A i = (2:ℂ)⁻¹ • origin A 0 := by
  rw [← unit_defect A e v i] at b
  have f := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm b (sq_nonneg _))))
  apply T_injective A 2
  rw [map_smul,send,send,← f,inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

end Conditional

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
