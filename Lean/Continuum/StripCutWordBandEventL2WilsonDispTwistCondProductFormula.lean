import StripCutWordBandEventL2WilsonDispTwistCondTests
/-! Every positive-time matrix entry in the collapsed family factors exactly. -/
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

def scalarValue (i : ℕ) : ℂ := if i = 0 then 1 else (2:ℂ)⁻¹

lemma ScalarSpace.coefficient (h : ScalarSpace A₀) (i : ℕ) :
    origin A₀ i = scalarValue i • origin A₀ 0 := by
  cases i with
  | zero => simp [scalarValue]
  | succ i => simpa only [scalarValue, Nat.succ_ne_zero, if_false] using h.1 i

lemma ScalarSpace.state_eq (h : ScalarSpace A₀) (v : ∀ s, T s (origin A₀ 0) = origin A₀ 0)
    (i : ℕ) {b : ℝ} (p : 0 < b) :
    state (A:=A₀) ⟨i,b,p⟩ = scalarValue i • origin A₀ 0 := by
  have f : state (A:=A₀) ⟨i,b,p⟩ = T (⟨b,p.le⟩ : ℝ≥0) (origin A₀ i) :=
    (at_time ⟨b,p.le⟩ p i).symm
  rw [f,h.coefficient i,map_smul,v]

theorem ScalarSpace.data (h : ScalarSpace A₀) (e : ‖origin A₀ 0‖ = 1)
    (v : ∀ s, T s (origin A₀ 0) = origin A₀ 0) {b : ℝ} (p : 0 < b) (i j : ℕ) :
    A₀.data b i j = scalarValue i * scalarValue j := by
  have t := correlation (A:=A₀) ⟨i,b/2,half_pos p⟩ ⟨j,b/2,half_pos p⟩
  rw [h.state_eq v,h.state_eq v,inner_smul_left,inner_smul_right,inner_self_eq_norm_sq_to_K,e] at t
  change _ = A₀.data (b/2+b/2) i j at t
  rw [add_halves] at t
  rw [← t]
  have b₂ : (starRingEnd ℂ) 2 = 2 := by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]
  by_cases l : i = 0 <;> simp [scalarValue,l,b₂]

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
