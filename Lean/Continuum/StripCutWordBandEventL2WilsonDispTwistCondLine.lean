import StripCutWordBandEventL2WilsonDispTwistCondHalves
/-! Totality of the reconstructed time states leaves exactly the complex line of the unit. -/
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

theorem unit_span (A : Law) (v : ∀ s, T s (origin A 0) = origin A 0)
    (h : ∀ i, origin A (i+1) = (2:ℂ)⁻¹ • origin A 0) :
    Submodule.span ℂ ({origin A 0} : Set (Space A)) = ⊤ := by
  let W := Submodule.span ℂ ({origin A 0} : Set (Space A))
  have e : origin A 0 ∈ W := Submodule.subset_span (Set.mem_singleton _)
  refine top_unique fun f _ => Reconstruct.total (P:=fun z => z ∈ W)
    W.closed_of_finiteDimensional W.zero_mem (fun _ _ => W.add_mem)
    (fun c _ => W.smul_mem c) ?_ f
  rintro ⟨i,t,p⟩
  have b : state (A:=A) ⟨i,t,p⟩ = T (⟨t,p.le⟩ : ℝ≥0) (origin A i) :=
    (at_time ⟨t,p.le⟩ p i).symm
  rw [b]
  cases i with
  | zero => rw [v]; exact e
  | succ i => rw [h,map_smul,v]; exact W.smul_mem _ e

theorem rank_one (A : Law) (e : ‖origin A 0‖ = 1)
    (v : ∀ s, T s (origin A 0) = origin A 0)
    (h : ∀ i, origin A (i+1) = (2:ℂ)⁻¹ • origin A 0) :
    Module.finrank ℂ (Space A) = 1 := by
  have y : origin A 0 ≠ 0 := norm_pos_iff.mp (by rw [e]; norm_num)
  exact (finrank_eq_one_iff_of_nonzero (origin A 0) y).mpr (unit_span A v h)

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
