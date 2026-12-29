import StripCutWordBandEventL2WilsonDispTwistBlockDomination
/-! An exponential of the bounded strip response has a uniform Haar mean on a growing range of parameters. -/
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


def mg (n : ℕ) (s : ℝ) (A : SU) := exp (s * profile n A)

lemma mg_cont (n : ℕ) (s : ℝ) : Continuous (mg n s) :=
  Real.continuous_exp.comp (continuous_const.mul (profile_cont n))

lemma chord {x : ℝ} (s : ℝ) (p : 0 ≤ x) (q : x ≤ 1) : exp (s*x) ≤ 1 + exp s * x := by
  have b := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ s)
    (sub_nonneg.mpr q) p (sub_add_cancel 1 x)
  rw [smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_eq_mul,mul_zero,zero_add,mul_comm x s,Real.exp_zero] at b
  linarith only [p,b]

theorem haar_mg {s : ℝ} (p : (2*256^3) * exp s ≤ scale3 n) :
    (∫ A, mg n s A ∂Torus.haar) ≤ 2 := by
  have u := integral_mono ((mg_cont n s).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((integrable_const (1:ℝ)).add ((profile_int Torus.haar n).const_mul (exp s)))
    (fun A => chord s (exp_pos _).le (profile_le n A))
  simp only [Pi.add_apply] at u
  rw [integral_add (integrable_const _) ((profile_int Torus.haar n).const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul] at u
  have e := mul_le_mul_of_nonneg_right p (show 0 ≤ response Torus.haar n from
    integral_nonneg fun _ => (exp_pos _).le)
  have t := haar_profile n
  unfold response at e t
  linarith only [e,t,u]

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
