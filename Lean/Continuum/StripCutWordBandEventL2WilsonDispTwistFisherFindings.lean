import StripCutWordBandEventL2WilsonDispTwistFisherSharp
/-! Simultaneous statements at each cutoff for the loop and for all positive representatives. -/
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
namespace Fisher
open Conditional Block
variable {k : ℤ}

variable {A m l : ℕ} {x : Plane.Base (dim 1 A A)} {o : Fin 2}
variable {u : ℝ} {V : SU}

def Outcome (β : ℝ) (k : ℤ) (A m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2)
    (d n : ℕ) (u C : ℝ) :=
  let p := rail A m l x o
  let q := basedStrip x o d
  let L := loopAt A m l x o d
  let ν := Conditional.marginal β k m l q
  let ρ := Conditional.marginal β 0 m l q
  let B := rate u C * (n:ℝ)
  ∃ V : SU, Close ν d n u C V ∧ Reading ρ ν (V^d) u ∧
    (∀ F, Model β F L ν →
      Rough (liftWeight β F) p d n (rate u C) ∧
      Bites β F p d (B*(d:ℝ)^2/2) ∧ u/2 ≤ lost β F p d V) ∧
    (∀ r, Resolves β k m l q r → Sharp ρ r (B/2))

lemma close_near {μ : Measure SU} (h : Signal μ d n u C V)
    (z : 0 < d) (b : 4*C ≤ n) (v : 0 < n) : V ∈ nearId := by
  have e := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds V))
  have t : (1:ℝ) ≤ d := by exact_mod_cast z
  have y := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (one_le_pow₀ t (n:=2)) (Nat.cast_nonneg (α:=ℝ) n)) e
  change 1/2 < halfTrace V
  apply lt_of_mul_lt_mul_left _ (Nat.cast_nonneg (α:=ℝ) n)
  linarith only [y,b,h.small,show (0:ℝ) < n by exact_mod_cast v]

end Fisher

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
