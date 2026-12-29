import StripCutWordBandEventL2WilsonDispTwistBlockProject
/-! Costs for one real statistic on the original physical box. -/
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

def signal (α : ℕ → ℝ) (R l : ℝ) (P Q Z : ℕ → ℝ) (i t : ℕ) (o : Fin 2)
    (x : Plane.Base (spatialShape α R l t)) (M : ℕ) :=
  blockScore x o (2^Conditional.index α R (Z i) t) (edgeScale α R P Q i t o) M

def Lifted (g : ℝ) (k : ℤ) (α : ℕ → ℝ) (R l : ℝ) (P Q Z : ℕ → ℝ)
    (i t : ℕ) (o : Fin 2) (u r : ℝ) :=
  ∀ (x : Plane.Base (spatialShape α R l t)) (M : ℕ), 0 < M → M < ticksAt α R l t →
    let q := signal α R l P Q Z i t o x M
    Costs (Torus.beta g (α t)) k (Conditional.readout (leftTime α R l t) (rightTime α R t) q)
      ((spatialLaw g 0 α R l 0 t).map q) ((spatialLaw g k α R l 0 t).map q) (pass M u) u r M

lemma AllBlocks.costs {l : ℝ} (p : 0 ≤ Torus.beta g (α t)) (b : 0 ≤ r)
    (h : AllBlocks g k α R l P Q Z i t o u r) :
    Lifted g k α R l P Q Z i t o u r := by
  intro x M y m
  exact processed p k (leftTime α R l t) (rightTime α R t) x o b (h x M y m)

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
