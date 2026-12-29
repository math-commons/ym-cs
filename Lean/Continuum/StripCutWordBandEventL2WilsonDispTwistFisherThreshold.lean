import StripCutWordBandEventL2WilsonDispTwistFisherFinite
/-! Sufficient mesh thresholds for the local lower bounds. -/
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

theorem threshold (k : ℤ) (m l : ℕ) (p : 0 < u) (b : 0 < C) (t : ℝ)
    (f : ∀ n : ℕ, t ≤ √(n:ℝ) → ∀ μ : Measure SU, IsProbabilityMeasure μ →
      u ≤ movedMean μ n 1 → ∀ j : ℕ, ∃ V, Close μ (2^j) n u C V)
    (g : 0 ≤ β) (a : 0 ≤ K) (q : 2^j < A) (r : β ≤ K*((2^j:ℕ):ℝ))
    (z : t ≤ √(n:ℝ)) (v : 0 < n) (e : 4*C ≤ n)
    (d : 12*K*C ≤ n) (s : 12*K ≤ rate u C*n)
    (h : u ≤ response ((law β k A A m l).map (stripLoop x o (2^j))) n) :
    Outcome β k A m l x o (2^j) n u C := by
  letI := law_probability g k A A m l
  rw [based_mean] at h
  obtain ⟨V,y⟩ := f n z _ (Measure.isProbabilityMeasure_map
    (based_cont x o (2^j)).measurable.aemeasurable) h j
  apply finite g y q b p v e
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
    linarith only [y.toSignal.budget a r,d]
  linarith only [mul_le_mul_of_nonneg_right r (Nat.cast_nonneg (α:=ℝ) (2^j)),
    mul_le_mul_of_nonneg_right s (sq_nonneg ((2^j:ℕ):ℝ))]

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
