import ForceBudget
/-!
# Charge a finite set of plaquettes at half of the coupling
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

variable {β A B c D : ℝ} {k : ℤ} {f g u v : Field N → ℂ}
open Vacuum.Forest

def toll (β : ℝ) (S : Finset (Place N)) (U : Field N) :=
  Complex.ofReal (∏ i ∈ S, Real.exp (β/2*mark true i U))

def read (β : ℝ) (k : ℤ) (S : Finset (Place N)) (f : Field N → ℂ) :=
  sample β k (fun U => f U * toll β S U)

lemma toll_cont (β : ℝ) (S : Finset (Place N)) : Continuous (toll β S) :=
  Complex.continuous_ofReal.comp (continuous_finsetProd S fun i _ =>
    ((continuous_const (y:=β/2)).mul (mark_cont true i)).rexp)

lemma read_sub (β : ℝ) (k : ℤ) (S : Finset (Place N)) (a : Continuous f) (y : Continuous g) :
    read β k S f - read β k S g = read β k S (fun U => f U - g U) := by
  have u (F : Field N → ℂ) (r : Continuous F) :
      Integrable (fun U => density β k U * (F U * toll β S U)) (prior N) :=
    ((density_continuous β k).mul (r.mul (toll_cont β S))).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  simp only [read,sample,sub_mul,mul_sub,integral_sub (u f a) (u g y)]

lemma read_bound (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Mirror.Funded N β k D c) (S : Finset (Place N)) (u : Budget f A) :
    ‖read β k S f‖ ≤ A * (Real.exp (c*S.card) * ‖Z N β k‖) := by
  have v : Mirror.Charge β (c + -c) (fun x => Real.exp (β/2*x)) :=
    ⟨by fun_prop,fun x => (Real.exp_pos _).le,fun x _ => by simp⟩
  obtain ⟨F,h⟩ := u.ok
  have q := F.charged d p b w v S
  have z := (Real.exp_pos _).trans_le (Mirror.signed_tree (β:=β) d p (by linarith) k)
  rw [expectation,h,norm_div,div_le_iff₀ z,neg_mul,neg_neg] at q
  have e : read β k S f = (A:ℂ)*sample β k (fun U => f U / (A:ℂ) * toll β S U) := by
    rw [read,sample,sample,← integral_const_mul]
    apply integral_congr_ae
    refine Eventually.of_forall fun U => ?_
    have := Complex.ofReal_ne_zero.mpr u.pos.ne'
    dsimp only
    field_simp
  rw [e,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos u.pos]
  exact mul_le_mul_of_nonneg_left q u.pos.le

#print axioms toll_cont
#print axioms read_sub
#print axioms read_bound

end Pulse
end YMCS.Torus.WilsonLoop.Time
