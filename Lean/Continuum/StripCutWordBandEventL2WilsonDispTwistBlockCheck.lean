import StripCutWordBandEventL2WilsonDispTwistBlockJoined
/-! The required local upper estimate holds for the actual level-zero law at every mesh that fits the strip. -/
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
namespace Block
variable {k : ℤ}

open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

variable {o : Fin 2}
open Conditional
variable {M : ℕ} {u r s : ℝ}

theorem stable_zero (w : Scales α R g L ψ φ) (Z : ℕ → ℝ)
    (v : ∀ i, 0 < P i ∨ 0 < Q i) :
    Stable g 0 α R L P Q Z ψ φ := by
  intro i
  refine ⟨Conditional.along P i,along_pos (v i),?_⟩
  intro ε p
  refine ⟨1,one_pos,Eventually.frequently ?_⟩
  filter_upwards [less_ticks w (Z i)] with a f
  apply Eventually.frequently
  filter_upwards [f] with t b
  refine ⟨(0,0),?_⟩
  intro A m l d n V _
  have j : 2^Conditional.index α R (Z i) (ψ t) < A := (bracket _ _ _ _).1.trans_lt b
  exact lt_of_le_of_lt (no_jump (route m l (0,0) (Conditional.along P i) j).1 (w.beta t) _ n V) p

theorem zero_again (w : Scales α R g L ψ φ) (y : ∀ i, 0 < Z i)
    (v : ∀ i, 0 < P i ∨ 0 < Q i)
    (d : Original g 0 (ribbon α R L P Q Z) (fun _ => 0) ψ φ A₀) :
    ScalarSpace A₀ :=
  stable_rank w y d (stable_zero w Z v)

end Block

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
