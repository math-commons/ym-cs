import ForceDisk
/-!
# All complex derivatives are signed moments of the scaled force
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}
variable (e : (N 2).val = n+1)

open Vacuum.Forest
variable (x : Base N) {c D : ℝ}
variable {R : ℝ} {w : ℂ}
open YMCS.Marked.FiniteLevel.Flow.Physical

def power (β : ℝ) (m : ℕ) (s : Sample N) := (score e x β s:ℂ)^m
def weight (β : ℝ) (k m : ℕ) (s : Sample N) := density β k s.1 * power e x β m s
def responseAt (β : ℝ) (k m : ℕ) (w : ℂ) :=
  MarkedIntegral.response (lawSample N) (weight e x β k m) (fun s => score e x β s) w /
    Z N β k
def forceMoment (β : ℝ) (k m : ℕ) :=
  (∫ s, density β k s.1 * (score e x β s:ℂ)^m ∂lawSample N) / Z N β k

lemma first (β : ℝ) (k : ℕ) : transform e x β k = responseAt e x β k 0 := by
  funext w
  simp only [transform,laplace,responseAt,MarkedIntegral.response,weight,power,pow_zero,mul_one]

lemma deriv_at (β : ℝ) (k m : ℕ) (w : ℂ) :
    HasDerivAt (responseAt e x β k m) (responseAt e x β k (m+1) w) w := by
  have a : Continuous (fun s : Sample N => (score e x β s:ℂ)) :=
    Complex.continuous_ofReal.comp (score_cont e x β)
  have c : Continuous (weight e x β k m) :=
    ((density_continuous β k).comp continuous_fst).mul (a.pow m)
  obtain ⟨b,h⟩ := isCompact_univ.exists_bound_of_continuousOn a.continuousOn
  have y : MarkedIntegral.Bounded (fun s => (score e x β s:ℂ)) :=
    ⟨a.measurable,_,(norm_nonneg _).trans (h (1,1) (Set.mem_univ _)),
      fun s => h _ (Set.mem_univ _)⟩
  have u := (MarkedIntegral.derivative
    (c.integrable_of_hasCompactSupport (μ:=lawSample N) (.of_compactSpace _)) y w).div_const
      (Z N β k)
  have g : (fun s => weight e x β k m s * (score e x β s:ℂ)) = weight e x β k (m+1) := by
    funext s
    simp only [weight,power,pow_succ,mul_assoc]
  rw [g] at u
  exact u

lemma entire (β : ℝ) (k : ℕ) : Differentiable ℂ (transform e x β k) := by
  rw [first]
  exact fun w => (deriv_at e x β k 0 w).differentiableAt

lemma derivatives (β : ℝ) (k m : ℕ) :
    iteratedDeriv m (transform e x β k) 0 = forceMoment e x β k m := by
  have h : iteratedDeriv m (transform e x β k) = responseAt e x β k m := by
    induction m with
    | zero => rw [iteratedDeriv_zero,first]
    | succ m ih =>
      rw [iteratedDeriv_succ,ih]
      exact funext fun w => (deriv_at e x β k m w).deriv
  rw [h]
  simp only [responseAt,MarkedIntegral.response,weight,power,forceMoment,zero_mul,
    Complex.exp_zero,mul_one]

#print axioms deriv_at
#print axioms entire
#print axioms derivatives

end Pulse
end YMCS.Torus.WilsonLoop.Time
