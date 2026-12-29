import StripCutWordBandEventL2WilsonDispTwistBlockOrigins
/-! At every prescribed exponential rate a whole row separates the two theories. -/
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

def region (α : ℕ → ℝ) (R l : ℝ) (P Q Z : ℕ → ℝ) (i t : ℕ) (o : Fin 2)
    (x : Plane.Base (spatialShape α R l t)) (M : ℕ) (u : ℝ) :=
  event x o (2^Conditional.index α R (Z i) t) (edgeScale α R P Q i t o) M u

def AllBlocks (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R l : ℝ) (P Q Z : ℕ → ℝ) (i t : ℕ)
    (o : Fin 2) (u r : ℝ) :=
  ∀ (x : Plane.Base (spatialShape α R l t)) (M : ℕ), 0 < M → M < ticksAt α R l t →
    Separated (spatialLaw g 0 α R l 0 t) (spatialLaw g k α R l 0 t)
      (region α R l P Q Z i t o x M u) u r M

theorem series (w : Scales α R g L ψ φ) (p : 0 < c)
    (h : Conditional.Survives g k α R L P Q Z ψ φ i c)
    (y : 0 < Z i) (v : 0 < Spatial.width P Q i o) (r : ℝ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
      AllBlocks g k α R (L (φ a)) P Q Z i (ψ t) o (amplitude c) r := by
  obtain ⟨s,l,b⟩ := parameters _ r (amplitude_pos p) (budget R g (Z i))
  have z := (edge_grow w v).eventually (eventually_ge_atTop (2*256^3*exp s))
  filter_upwards [mean_at_all w p h,less_ticks w (Z i)] with a f e
  filter_upwards [f,e,z,fixed_width w y] with t m q d j
  intro x M bM lM
  have u := (bracket _ _ _ _).1.trans_lt q
  exact (Block.compare (w.beta t) k (budget_pos w.length w.coupling y).le j l d u bM lM
    (leftTime α R (L (φ a)) (ψ t)) (rightTime α R (ψ t)) x (amplitude_pos p) (m o)).mono b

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
