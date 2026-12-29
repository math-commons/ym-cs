import StripCutWordBandEventL2WilsonDispTwistCondChain
/-! The fixed strip on the original lattice, with no change of the temporal cut. -/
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


def leftTime (α : ℕ → ℝ) (R l : ℝ) (t : ℕ) :=
  reserve α R (l-2*0-4) (2*(2*0)) t
def rightTime (α : ℕ → ℝ) (R : ℝ) (t : ℕ) :=
  2*(2*0)*ticksAt α R 1 t + (4*ticksAt α R 1 t-1)
def observe (α : ℕ → ℝ) (R l z : ℝ) (t : ℕ) (o : Fin 2) :=
  readout (leftTime α R l t) (rightTime α R t)
    (stripLoop (N:=spatialShape α R l t) (0,0) o (2^index α R z t))

lemma observe_meas (α : ℕ → ℝ) (R l z : ℝ) (t : ℕ) (o : Fin 2) :
    Measurable (observe α R l z t o) :=
  readout_meas _ _ (strip_cont _ _ _).measurable

theorem physical (w : Scales α R g L ψ φ) (u : 0 < Z i) (p : 0 < c)
    (h : Hit g k α R L P Q Z ψ φ i c) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ o : Fin 2,
      let n := edgeScale α R P Q i (ψ t) o
      Certificate (Torus.beta g (α (ψ t))) k (observe α R (L (φ a)) (Z i) (ψ t) o)
        (fixedLaw g 0 α R L (Z i) ψ φ a t o) (fixedLaw g k α R L (Z i) ψ φ a t o)
        n (8*c^2) (scale3 n * price (budget R g (Z i))) := by
  filter_upwards [prescribed w u p h] with a r
  filter_upwards [r] with t f
  intro o n
  exact scalar (n:=n) (w.beta t) k (leftTime α R (L (φ a)) (ψ t)) (rightTime α R (ψ t))
    (strip_cont (N:=spatialShape α R (L (φ a)) (ψ t)) (0,0) o (2^index α R (Z i) (ψ t))).measurable
    (f o)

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
