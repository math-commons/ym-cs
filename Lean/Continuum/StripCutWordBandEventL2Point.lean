import StripCutWordBandEventL2Step
import StripCutWordBandEventL2Decreasing
/-! A pointwise inverse-square bound in actual link distance. Moving the outer argument through the midpoint is allowed by Hermitian reflection. -/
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
variable {β : ℝ} {k : ℤ} {A B : ℕ} {u v : Word A B d} {N : Shape}

lemma transfer_down (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (e : n ≤ m) (s : ℕ) :
    corr β k u m (n+s) ≤ corr β k u (m+s) n := by
  rcases le_total (n+s) m with a|a
  · exact down p k u a
  have q := down p k u (show n+(m-n) ≤ n+s by omega)
  rw [Nat.add_sub_of_le e,show n+s+(m-n)=m+s by omega,flip p k u (n+s) m] at q
  exact q

lemma wide_budget (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (e : s ≤ m) :
    second (corr β k u) m 0 s ≤ variance β k (u 0) (m+2*s) 0 := by
  have x := (sandwich p k (u 0) (m+2*s) 0).2.1
  have y := (sandwich p k (u 0) (m+s) s).1
  rw [single_word] at x
  rw [single_word,marked_eq p k _ (by omega : m+s+s=m+2*s+0)] at y
  have t := transfer_down p k u e s
  rw [second,zero_add,zero_add,variance]
  change corr β k u (m+2*s) 0 ≤ _ at x
  change _ ≤ corr β k u (m+s) s at y
  rw [two_mul s]
  rw [two_mul s] at x y
  linarith only [x,y,t]

theorem point (p : 0 ≤ β) (k : ℤ) (u : Word A B 0)
    (z : 0 < s) (e : s ≤ m) :
    (s:ℝ)^2*second (corr β k u) (m+(s-1)) (s-1) 1 ≤
      variance β k (u 0) (m+2*s) 0 := by
  have a := stretch p k u m 0 (s-1)
  rw [zero_add,← Nat.cast_one (R := ℝ),← Nat.cast_add,Nat.sub_add_cancel z] at a
  exact a.trans (wide_budget p k u e)

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
