import StripCutWordBandEventL2WilsonDispTwistLoss
/-! At level zero, every fixed label of positive smearing width satisfies the quantitative damping estimate at all sufficiently large selected volumes and then all sufficiently fine selected meshes. -/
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
open Spatial
open Reconstruct
variable {g : ℝ} {k : ℤ} {α L : ℕ → ℝ} {D : ℕ → ℕ → ℕ} {H₀ : ℕ → ℝ}
    {A₀ : Law} {U : ListWords α R L D}
variable {ι : ℕ → ℕ} {i : ℕ} {m₀ : ℝ}

variable {V : Slices α R L}

variable {P Q Z : ℕ → ℝ}

variable {a t : ℕ}

theorem decay (w : Scales α R g L ψ φ) (u : 0 < Z i) (P Q : ℕ → ℝ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop,
      scale3 (perimeterSize α R P Q i (ψ t)) * (price (budget R g (Z i)) *
        laplaceAt g 0 α R L P Q Z ψ φ i a t) ≤ 2*(256:ℝ)^3 := by
  filter_upwards [less_ticks w (Z i),fits_rim w P Q i] with a x y
  filter_upwards [x,y,dyadic_width w u] with t b f z
  obtain ⟨j,c,v⟩ := z
  let E := rim α R L P Q ψ φ i a t
  have m : E.card = perimeterSize α R P Q i (ψ t) := f.2
  have q : E.Nonempty := by
    apply card_pos.mp
    rw [m,perimeterSize]
    have := positive_ticks α R (P i) (ψ t)
    omega
  rw [← m]
  exact cubic_loss (w.beta t) (budget_pos w.length w.coupling u).le v c b _ _ q

theorem uniform_slope (w : Scales α R g L ψ φ) (u : 0 < Z i) (P Q : ℕ → ℝ) (r : ℕ) :
    ∀ᶠ a in atTop, ∀ᶠ t in atTop, ∀ s,
      scale3 (perimeterSize α R P Q i (ψ t)) * (price (budget R g (Z i)) *
        (16 * (4*(r:ℝ)+1)^2 * pathSlope g 0 α R L P Q Z ψ φ i r a t s ^ 2)) ≤
          2*(256:ℝ)^3 := by
  filter_upwards [decay w u P Q,slope_loss w 0 P Q Z i r] with a x y
  filter_upwards [x,y] with t b e
  exact fun s => (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (e s) (price_pos _).le) (scale3_nn _)).trans b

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
