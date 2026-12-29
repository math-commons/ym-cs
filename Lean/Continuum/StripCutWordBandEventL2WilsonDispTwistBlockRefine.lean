import StripCutWordBandEventL2WilsonDispTwistBlockJump
/-! The threshold for the rotation estimate is eventually met in every positive physical direction. -/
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

theorem edge_top (w : Scales α R g L ψ φ) (v : 0 < Spatial.width P Q i o) :
    Tendsto (fun t => (edgeScale α R P Q i (ψ t) o:ℝ)) atTop atTop := by
  apply tendsto_atTop_mono _ (ticks_grow w v)
  intro t
  simp only [edgeScale,Nat.cast_le]
  omega

lemma ready (w : Scales α R g L ψ φ) (v : 0 < Spatial.width P Q i o)
    (p : 0 < u) (C K b : ℝ) :
    ∀ᶠ t in atTop,
      let n := edgeScale α R P Q i (ψ t) o
      b ≤ √(n:ℝ) ∧ 0 < n ∧ 24*K*C ≤ (n:ℝ)*u := by
  have f := edge_top w v
  filter_upwards [(Real.tendsto_sqrt_atTop.comp f).eventually (eventually_ge_atTop b),
    f.eventually (eventually_gt_atTop 0),(f.atTop_mul_const p).eventually
      (eventually_ge_atTop (24*K*C))] with t a h j
  refine ⟨a,?_,j⟩
  exact_mod_cast (show (0:ℝ) < edgeScale α R P Q i (ψ t) o from h)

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
