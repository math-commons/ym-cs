import StripCutWordBandEventL2WilsonDispTwistBlockQuiet
/-! Dyadic roots keep the small factor from the total angle, including after multiplication by the strip length squared. -/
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


lemma refined_root {Q : SU} (p : Q ∈ nearId) (j : ℕ) {a : ℝ}
    (u : a*(1-halfTrace Q) ≤ halfTrace Q) :
    ∃ V : SU, V^(2^j:ℕ) = Q ∧ V ∈ nearId ∧
      (a*((2:ℝ)^j)^2)*(1-halfTrace V) ≤ halfTrace V := by
  induction j with
  | zero => exact ⟨Q,by simp,p,by simpa using u⟩
  | succ j ih =>
    obtain ⟨W,h,y,c⟩ := ih
    obtain ⟨V,l,r,t⟩ := halve y
    have e := half_step y r ((le_abs_self _).trans (half_bounds V)) t c
    refine ⟨V,?_,e.1,?_⟩
    · rw [pow_succ',pow_mul,l,h]
    rw [pow_succ (2:ℝ) j]
    linarith only [e.2]

lemma tiny_root {Q : SU} (p : Q ∈ nearId) (j : ℕ) (a : 0 < C)
    (u : (n:ℝ)*(1-halfTrace Q) ≤ C) :
    ∃ V : SU, V^(2^j:ℕ) = Q ∧
      (n:ℝ)*((2^j:ℕ):ℝ)^2*(1-halfTrace V) ≤ 2*C := by
  have y : (n:ℝ)/(2*C)*(1-halfTrace Q) ≤ halfTrace Q := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    change 1/2 < halfTrace Q at p
    linarith only [u,mul_lt_mul_of_pos_left p a]
  obtain ⟨V,h,_,r⟩ := refined_root p j y
  have e := r.trans ((le_abs_self _).trans (half_bounds _))
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_one (by positivity)] at e
  exact ⟨V,h,by push_cast; exact e⟩

lemma wilson_cost (a : 0 ≤ K) (h : β ≤ K*(d:ℝ)) {V : SU}
    (u : (n:ℝ)*(d:ℝ)^2*(1-halfTrace V) ≤ 2*C) :
    (n:ℝ)*(6*β*d*(1-halfTrace V)) ≤ 12*K*C := by
  have t := sub_nonneg.mpr ((le_abs_self _).trans (half_bounds V))
  linarith only [mul_le_mul_of_nonneg_left u a,mul_le_mul_of_nonneg_right h
    (mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) (Nat.cast_nonneg (α:=ℝ) d)) t)]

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
