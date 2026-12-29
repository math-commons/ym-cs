import StripCutWordBandEventL2WilsonDispTwistRoot
/-! Iteration of the midpoint gives a dyadic root with quadratic control, uniformly on the same neighborhood. -/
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
lemma half_step {x y M : ℝ} (q : 1/2 < y) (p : 0 < x) (l : x ≤ 1)
    (e : 2*x^2 = 1+y) (u : M*(1-y) ≤ y) :
    1/2 < x ∧ 4*M*(1-x) ≤ x := by
  have a : 1/2 < x := by nlinarith
  have j : 4*y ≤ 2*x*(1+x) := by nlinarith
  refine ⟨a,?_⟩
  apply le_of_mul_le_mul_right _ (show 0 < 2*(1+x) by positivity)
  have z : 1-y = 2*(1-x)*(1+x) := by linarith only [e]
  rw [z] at u
  linarith only [u,j]

theorem root_control {Q : SU} (p : Q ∈ nearId) (j : ℕ) :
    ∃ V : SU, V^(2^j:ℕ) = Q ∧ V ∈ nearId ∧ ((2:ℝ)^j)^2 * (1-halfTrace V) ≤ halfTrace V := by
  induction j with
  | zero =>
    refine ⟨Q,by simp,p,?_⟩
    change 1/2 < halfTrace Q at p
    norm_num
    linarith
  | succ j ih =>
    obtain ⟨W,h,u,c⟩ := ih
    obtain ⟨V,l,r,t⟩ := halve u
    have e := half_step u r ((le_abs_self _).trans (half_bounds V)) t c
    refine ⟨V,?_,e.1,?_⟩
    · rw [pow_succ',pow_mul,l,h]
    rw [pow_succ (2:ℝ) j]
    linarith only [e.2]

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
