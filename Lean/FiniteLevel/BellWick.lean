import BellGaussian
/-!
# The Gaussian moments satisfy the pairing recurrence
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb Halving
namespace Physical
variable {I : Type} {lmt : Filter I} {W U : I → Shape} {b g : I → ℝ} {L H : Period}
variable {t : ℝ} {z : ℂ} {d : ℕ}

namespace Bell
variable {R h s a w : ℝ}

def wickMoment (s : ℝ) : ℕ → ℂ
  | 0 => 1
  | 1 => 0
  | d+2 => s * ((d:ℂ)+1) * wickMoment s d

lemma gaussian_deriv (s : ℝ) :
    deriv (gaussian s) = fun z => (s:ℂ) * ((id : ℂ → ℂ) * gaussian s) z := by
  funext z
  have e := (((((hasDerivAt_id' z).pow 2).const_mul (s:ℂ)).div_const 2).cexp).deriv
  change deriv (fun z => Complex.exp ((s:ℂ)*z^2/2)) z = _
  simp only [Pi.pow_apply] at e
  rw [e,Pi.mul_apply,id_eq,gaussian,quadratic]
  norm_num
  ring

lemma id_times (s : ℝ) (d : ℕ) :
    iteratedDeriv (d+1) (id * gaussian s) 0 =
      ((d:ℂ)+1) * iteratedDeriv d (gaussian s) 0 := by
  rw [iteratedDeriv_mul (contDiffAt_id) (gaussian_entire s).contDiff.contDiffAt]
  rw [sum_eq_single_of_mem 1 (by simp)]
  · simp [iteratedDeriv_id,Nat.choose_one_right]
  intro j _ a
  simp [iteratedDeriv_id,a]

theorem gaussian_moment (s : ℝ) : ∀ d : ℕ,
    iteratedDeriv d (gaussian s) 0 = wickMoment s d
  | 0 => by simp [wickMoment,gaussian,quadratic]
  | 1 => by rw [iteratedDeriv_one,gaussian_deriv];simp [wickMoment]
  | d+2 => by
    rw [iteratedDeriv_succ',gaussian_deriv,iteratedDeriv_const_mul (f:=id * gaussian s) _
      (contDiffAt_id.mul (gaussian_entire s).contDiff.contDiffAt),id_times,
      gaussian_moment s d,wickMoment,mul_assoc]

#print axioms gaussian_deriv
#print axioms id_times
#print axioms gaussian_moment
end Bell
end Physical
end YMCS.Marked.FiniteLevel.Flow
