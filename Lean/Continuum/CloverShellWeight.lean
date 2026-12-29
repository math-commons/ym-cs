import CloverResponseCombined
import CloverResponseCritical
/-! Integrate the normalized signed determinant against the pure law on the same box. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}

def weight (N : Shape) (β : ℝ) (k : ℤ) (U : Field N) :=
  (Z N β 0 / Z N β k) * determinant k U

lemma weight_cont (N : Shape) (β : ℝ) (k : ℤ) :
    Continuous (weight N β k) := continuous_const.mul (determinant_continuous k)

lemma signed (p : 0 ≤ β) (k : ℤ) (f : Field N → ℂ) :
    expectation β k f = expectation β 0 (fun U => weight N β k U * f U) := by
  rw [Replicas.normalize p k f]
  simp only [weight,mul_assoc,avg_left]

lemma mean_weight (p : 0 ≤ β) (N : Shape) (k : ℤ) :
    expectation β 0 (weight N β k) = 1 := by
  have e := signed p k (fun _ : Field N => (1:ℂ))
  simp only [mul_one] at e
  exact e.symm.trans (avg_const (z_ne N k p) 1)

lemma weight_pure (p : 0 ≤ β) (U : Field N) :
    weight N β 0 U = 1 := by
  simp [weight,div_self (z_ne N 0 p),determinant]

def marginal (T : Set (Site N)) (β : ℝ) (k : ℤ) :=
  relax T β (weight N β k)

lemma marginal_cont (T : Set (Site N)) (β : ℝ) (k : ℤ) :
    Continuous (marginal T β k) := relax_cont _ _ (weight_cont _ _ _)

theorem signed_test (p : 0 ≤ β) (k : ℤ) (b : Continuous f) (e : Detached T f) :
    expectation β k f = expectation β 0 (fun U => marginal T β k U * f U) :=
  (signed p k f).trans (test_against T β (weight_cont N β k) b e)

end YMCS.Marked.Shell
end
