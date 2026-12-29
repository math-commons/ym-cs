import LinkExtremum
/-!
# Rough-pattern estimate with arbitrary independent bounded link factors
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

open Near LocalDet Vacuum.Forest
def Sources.eval (F : Sources N) (U : Field N) := ∏ e, F.fn e (U e)

lemma Sources.continuous (F : Sources N) : Continuous F.eval :=
  continuous_finsetProd _ fun e _ => (F.cont e).comp (continuous_apply e)

def initial (N : Shape) : Labels N := fun e => some (e,false,false)

def sourceTerm (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (F : Sources N) (S : Finset (Place N)) :=
  ∫ U, (density β k U * F.eval U) * ↑(∏ e ∈ S, a (mark true e U)) ∂prior N

lemma source_read (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (F : Sources N) (S : Finset (Place N)) :
    markScore β k a F (indicator S) (initial N) = ‖sourceTerm β k a F S‖ := by
  unfold markScore integralC sourceTerm
  apply congrArg norm
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp [observed,initial,Sources.eval,Sources.useAt,weighted,product,atMark,
    indicator,density,mul_assoc,mul_left_comm,mul_comm]

lemma scale_source (β : ℝ) (k : ℤ) (a : ℝ → ℝ) (F : Sources N) (S : Finset (Place N))
    (t : ℝ) :
    sourceTerm β k (boost t a) F S = ↑(exp (t * S.card)) * sourceTerm β k a F S := by
  unfold sourceTerm
  rw [← integral_const_mul]
  refine integral_congr_ae (.of_forall fun U => ?_)
  simp only [boost,prod_mul_distrib,prod_const,← Real.exp_nat_mul,mul_comm (S.card:ℝ) t,
    Complex.ofReal_mul]
  ring

theorem source_pattern (d : EvenBox N) {D β u r t : ℝ} {k : ℤ} {a : ℝ → ℝ}
    (p : Prices 1 D) (v : Radius N β k u) (b : 0 ≤ β) (w : 0 ≤ margin β k)
    (h : t + tax k D u ≤ margin β k * r) (f : Bad a r) (F : Sources N)
    (S : Finset (Place N)) : ‖sourceTerm β k a F S‖ ≤ exp (-(t * S.card)) * ‖Z N β k‖ := by
  obtain ⟨y,z⟩ := eliminate d β k F (a:=boost t a) (continuous_const.mul f.cont)
    (fun x => mul_nonneg (exp_pos _).le (f.lo x)) (indicator S) (initial N)
  have e : t ≤ margin β k * r := (le_add_of_nonneg_right (tax_nn p v)).trans h
  have q := pattern_cost d f w (fun _ => Nat.cast_nonneg _) e (pay d p v b h) y
  rw [source_read,scale_source,scaled_score,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (exp_pos _)] at z
  rw [Real.exp_neg,inv_mul_eq_div,le_div_iff₀ (exp_pos _),mul_comm]
  exact z.trans ((mul_le_mul_of_nonneg_left q (exp_pos _).le).trans_eq
    (by rw [Real.exp_neg,mul_inv_cancel_left₀ (exp_pos _).ne']))

end SiteCut

#print axioms SiteCut.Sources.continuous
#print axioms SiteCut.source_read
#print axioms SiteCut.scale_source
#print axioms SiteCut.source_pattern

end FiveBox
end YMCS.Marked.FiniteLevel
