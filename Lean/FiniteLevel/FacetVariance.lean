import FacetMaximum
/-!
# Reality and positive second moments of additive real face functions
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

variable {β : ℝ} {k : ℤ} {X : Field N → ℝ}

def mean (β : ℝ) (k : ℤ) (X : Field N → ℝ) :=
  (expectation β k (fun U => (X U : ℂ))).re
def moment (β : ℝ) (k : ℤ) (X : Field N → ℝ) :=
  (expectation β k (fun U => (X U : ℂ)^2)).re

def phases (β : ℝ) (k : ℤ) (X : Field N → ℝ) :=
  ∀ t : ℝ, ‖expectation β k (fun U => Complex.exp (↑(t * X U) * Complex.I))‖ ≤ 1

lemma scalar (β : ℝ) (k : ℤ) (A : Field N → ℂ) (c : ℂ) :
    expectation β k (fun U => A U * c) = expectation β k A * c := by
  simp only [expectation,← mul_assoc,integral_mul_const]
  ring

lemma phases.shift (v : phases β k X) (b : ℝ) : phases β k (fun U => X U - b) := by
  intro t
  simp only [mul_sub,Complex.ofReal_sub,sub_mul]
  simp only [sub_eq_add_neg,Complex.exp_add]
  rw [scalar,norm_mul,Complex.norm_exp]
  simpa using v t

lemma zne (N : Shape) (b : 0 ≤ β) (k : ℤ) : Z N β k ≠ 0 := by
  have u := (strict_trace N b k).2
  exact fun t => u.ne' (by rw [t];rfl)

theorem phases.positive (v : phases β k X) (b : 0 ≤ β) (h : Continuous X) :
    (expectation β k (fun U => (X U:ℂ))).im = 0 ∧ 0 ≤ moment β k X := by
  let A : Field N → ℂ := fun U => (X U:ℂ)*Complex.I
  have p : Continuous A := by unfold A;fun_prop
  have a := peak β k p (fun t => by simpa only [A,← mul_assoc,← Complex.ofReal_mul] using v t)
    (zne N b k)
  have d : (fun U => A U ^ 2) = (fun U => (X U:ℂ)^2 * (-1)) := by
    funext U
    simp [A,mul_pow,Complex.I_sq]
  rw [d,scalar,scalar,Complex.mul_I_re] at a
  simpa [moment] using a

lemma centered (b : 0 ≤ β) (h : Continuous X) (y : ℝ) :
    moment β k (fun U => X U-y) = moment β k X - 2*y*mean β k X + y^2 := by
  have i := density_integrable (N:=N) β k
  have p : Continuous (fun U => (X U:ℂ)) := Complex.continuous_ofReal.comp h
  have j := MarkedIntegral.times i (bounded p)
  have q : Integrable (fun U => density β k U * (X U:ℂ)^2) (prior N) :=
    MarkedIntegral.times i (bounded (p.pow 2))
  have sub : Integrable (fun U => density β k U * (X U:ℂ)^2 -
      (2*(y:ℂ))*(density β k U * X U)) (prior N) := q.sub (j.const_mul _)
  have a (U : Field N) : density β k U * (↑(X U-y):ℂ)^2 =
      density β k U * (X U:ℂ)^2 - (2*(y:ℂ))*(density β k U * X U) +
      (y:ℂ)^2*density β k U := by push_cast; ring
  simp only [moment,mean,expectation,a]
  rw [integral_add sub (i.const_mul ((y:ℂ)^2)),integral_sub q (j.const_mul _),
    integral_const_mul,integral_const_mul,add_div,sub_div,mul_div_assoc (2*(y:ℂ)),mul_div_assoc ((y:ℂ)^2)]
  change (_ + (y:ℂ)^2 * (Z N β k / Z N β k)).re = _
  rw [div_self (zne N b k)]
  simp [Complex.mul_re,← Complex.ofReal_pow]

theorem phases.variance (v : phases β k X) (b : 0 ≤ β) (h : Continuous X) :
    mean β k X ^ 2 ≤ moment β k X := by
  have q := ((v.shift (mean β k X)).positive b (h.sub continuous_const)).2
  rw [centered b h] at q
  linarith

#print axioms scalar
#print axioms phases.shift
#print axioms zne
#print axioms phases.positive
#print axioms centered
#print axioms phases.variance
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
