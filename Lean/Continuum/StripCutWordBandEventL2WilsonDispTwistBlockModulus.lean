import StripCutWordBandEventL2WilsonDispTwistBlockRequired
/-! A one-sided local quadratic bound suffices to exclude the necessary determinant response. -/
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

open Conditional
variable {L : Field N → SU} {p : ℕ → Site N × Axis} {a : Axis}
variable {A B : ℕ} {q : SliceSpace A B → SU} {V : SU}
variable {o : Fin 2} {x : Plane.Base (dim 1 A A)} {u : ℝ}

def Quadratic (β : ℝ) (k : ℤ) (A m l : ℕ) (x : Plane.Base (dim 1 A A))
    (o : Fin 2) (d n : ℕ) (B δ : ℝ) :=
  ∀ V : SU, (d:ℝ)^2*(1-halfTrace V) ≤ δ →
    defect β k (rail A m l x o) d (loopAt A m l x o d) n V ≤
      B*((d:ℝ)^2*(1-halfTrace V))

theorem rule_out {m l : ℕ} {B δ : ℝ} (z : 0 < n)
    (h : Jump β k A m l x o d n u C K) (q : Quadratic β k A m l x o d n B δ)
    (a : 0 ≤ B) (p : C ≤ (n:ℝ)*δ) (b : B*C < (n:ℝ)*u) : False := by
  obtain ⟨V,t,_,e⟩ := h
  rw [mul_assoc] at t
  have l := le_of_mul_le_mul_left (t.trans p) (show (0:ℝ) < n by positivity)
  have f := mul_le_mul_of_nonneg_left (e.trans (q V l)) (Nat.cast_nonneg n)
  linarith only [b,f,mul_le_mul_of_nonneg_left t a]

lemma pure_quadratic (g : 0 ≤ β) (m l : ℕ) (q : 2^j < A) (n : ℕ) (δ : ℝ) :
    Quadratic β 0 A m l x o (2^j) n 0 δ := by
  intro V _
  rw [zero_mul]
  exact no_jump (route m l x o q).1 g _ _ _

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
