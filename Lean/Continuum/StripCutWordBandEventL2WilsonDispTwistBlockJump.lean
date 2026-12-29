import StripCutWordBandEventL2WilsonDispTwistBlockNoJump
/-! On every sufficiently long edge the necessary variation falls on a compensated determinant integral. -/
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

def Jump (β : ℝ) (k : ℤ) (A m l : ℕ) (x : Plane.Base (dim 1 A A)) (o : Fin 2)
    (d n : ℕ) (u C K : ℝ) :=
  ∃ V : SU, (n:ℝ)*(d:ℝ)^2*(1-halfTrace V) ≤ C ∧
    (n:ℝ)*priceAt β d V ≤ 6*K*C ∧
    u ≤ defect β k (rail A m l x o) d (loopAt A m l x o d) n V

lemma Impact.jump {m l : ℕ} (h : Impact β k A m l x o d n u C)
    (g : 0 ≤ β) (a : 0 ≤ K) (r : β ≤ K*(d:ℝ)) (z : 0 < n)
    (b : 24*K*C ≤ (n:ℝ)*u) :
    Jump β k A m l x o d n (u/2) C K := by
  obtain ⟨V,t,e⟩ := h
  have q : (n:ℝ)*priceAt β d V ≤ 6*K*C := by
    unfold priceAt
    have f := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds V))
    linarith only [mul_le_mul_of_nonneg_left t a,mul_le_mul_of_nonneg_right r
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) d)) f)]
  have y : 4*priceAt β d V ≤ u := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (n:ℝ))
    linarith only [q,b]
  exact ⟨V,t,q,by linarith only [e,y,account g k m l x o d n V]⟩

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
