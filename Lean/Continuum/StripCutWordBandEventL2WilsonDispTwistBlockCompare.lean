import StripCutWordBandEventL2WilsonDispTwistBlockRate
/-! A finite probability separation for every block of admissible size and every starting base. -/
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

variable {A M : ℕ} {o : Fin 2} {u s : ℝ}

theorem compare (g : 0 ≤ β) (k : ℤ) (a : 0 ≤ K) (r : β ≤ K*((2^j:ℕ):ℝ))
    (z : 0 ≤ s) (b : 2*256^3*exp s ≤ scale3 n) (l : 2^j < A)
    (p : 0 < M) (v : M < A) (m t : ℕ) (x : Plane.Base (dim 1 A A)) (y : 0 < u)
    (h : ∀ w : Plane.Base (dim 1 A A), 2*u ≤
      response ((law β k A A m t).map (stripLoop w o (2^j))) n) :
    Separated (law β 0 A A m t) (law β k A A m t) (event x o (2^j) n M u)
      u (s*u - Real.log (Block.factor K)) M := by
  letI := law_probability g 0 A A m t
  letI := law_probability g k A A m t
  exact ⟨event_meas _ _ _ _ _ _,y,lower p y.le h,rate (chernoff z u
    (bound g a r b l v m t x o))⟩

lemma parameters (u r : ℝ) (h : 0 < u) (K : ℝ) :
    ∃ s : ℝ, 0 ≤ s ∧ r ≤ s*u - Real.log (Block.factor K) := by
  refine ⟨max 0 ((r+Real.log (Block.factor K))/u),le_max_left _ _,?_⟩
  exact le_sub_iff_add_le.mpr ((div_le_iff₀ h).mp (le_max_right _ _))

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
