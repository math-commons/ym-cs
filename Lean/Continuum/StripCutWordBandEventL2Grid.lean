import StripCutWordBandEventL2Decreasing
import StripCutWordBandEventL2SumRule
/-! On a fixed circumference, sample the actual diagonal at spacings of s links. Its values lie in an interval of length equal to the slice variance. -/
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

def sample (β : ℝ) (k : ℤ) (u : Word A B 0) (T s j : ℕ) :=
  corr β k u (T-(j+1)*s) ((j+1)*s-1)

variable {T : ℕ}

lemma interval (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (z : 0 < s)
    (l : (j+1)*s ≤ T) :
    marked β k (u 0) (T-1) 0 ^ 2 ≤ sample β k u T s j ∧
    sample β k u T s j ≤ marked β k ((u 0).mul (u 0)) (T-1) 0 := by
  have r : 0 < (j+1)*s := by positivity
  have y : T-(j+1)*s+((j+1)*s-1)=T-1+0 := by omega
  obtain ⟨x,b,_⟩ := sandwich p k (u 0) (T-(j+1)*s) ((j+1)*s-1)
  rw [single_word,marked_eq p k _ y] at x b
  exact ⟨x,b⟩

lemma sample_bend (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (z : 0 < s)
    (l : (j+3)*s ≤ T) : 0 ≤ curvatureAt (sample β k u T s) j := by
  have e := convex p k u (T-(j+3)*s) ((j+1)*s-1) s
  simp only [curvatureAt,sample,Nat.add_mul,one_mul] at l e ⊢
  rw [show T-(j*s+3*s)+s=T-(j*s+1*s+s) by omega,
    show j*s+s-1+s=j*s+s+s-1 by omega,
    show T-(j*s+3*s)+2*s=T-(j*s+s) by omega,
    show j*s+s-1+2*s=j*s+2*s+s-1 by omega] at e
  rw [show j*s+3*s=j*s+2*s+s by omega] at e
  simpa only [one_mul,sub_nonneg] using e

lemma sample_down (p : 0 ≤ β) (k : ℤ) (u : Word A B 0) (z : 0 < s)
    (l : 2*((j+2)*s) ≤ T) : sample β k u T s (j+1) ≤ sample β k u T s j := by
  have e := down p k u (show (j+1)*s-1+s ≤ T-(j+2)*s by
    simp only [Nat.add_mul,one_mul] at l ⊢; omega)
  simp only [sample,Nat.add_mul,one_mul] at l e ⊢
  rw [show j*s+s-1+s=j*s+s+s-1 by omega,
    show T-(j*s+2*s)+s=T-(j*s+s) by omega] at e
  rw [show j*s+2*s=j*s+s+s by omega] at e
  exact e

end Density

end Event

end Band

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
