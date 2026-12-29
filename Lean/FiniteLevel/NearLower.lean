import NearEnergy
/-!
# A signed partition lower bound relative to the finite free determinant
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

namespace Near
open Matrix LocalDet
open scoped Matrix.Norms.L2Operator

open Vacuum.Forest
variable {u β D : ℝ} {k : ℤ}

lemma volume_ge (N : Shape) : 1 ≤ BulkFree.volume N := by
  unfold BulkFree.volume
  exact_mod_cast (Fintype.card_pos (α:=Site N))

lemma relative_bound (d : EvenBox N) (β : ℝ) (k : ℤ) (u : ℝ) :
    ‖determinant k (1:Field N)‖ * ‖∫ U, relative β k u U ∂prior N‖ ≤ ‖Z N β k‖ := by
  rw [← norm_mul,← integral_const_mul]
  refine le_trans (le_of_eq ?_) (link_product d β k (taper_cont u) (taper_lo u) (taper_hi u))
  apply congrArg norm
  refine integral_congr_ae (.of_forall fun U => ?_)
  dsimp only
  rw [relative,Complex.ofReal_mul,density,← phase_mul k U,mask]
  ring

def loss (D u : ℝ) := 4 + 3*(D + 3*log u)

lemma loss_bound (N : Shape) (D u : ℝ) :
    exp (-(loss D u * BulkFree.volume N)) ≤
      exp (-(3 * BulkFree.volume N)) / 2 * exp (3 * BulkFree.volume N * (-D-3*log u)) := by
  rw [div_mul_eq_mul_div,← Real.exp_add,le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  have e : 2 ≤ exp (BulkFree.volume N) := by
    linarith [Real.add_one_le_exp (BulkFree.volume N),volume_ge N]
  refine (mul_le_mul_of_nonneg_left e (exp_pos _).le).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp,loss]
  exact le_of_eq (by ring)

theorem partition_lower (d : EvenBox N) (p : Prices 1 D) (b : 0 ≤ β) (r : Radius N β k u) :
    ‖determinant k (1:Field N)‖ * exp (-(loss D u * BulkFree.volume N)) ≤ ‖Z N β k‖ := by
  refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) (relative_bound d β k u)
  refine (loss_bound N D u).trans ((mul_le_mul_of_nonneg_left (mask_cost N p r.one)
    (by positivity : 0 ≤ exp (-(3 * BulkFree.volume N))/2)).trans ?_)
  have h := relative_int N β k u
  have e : Integrable (mask u) (prior N) :=
    (mask_cont u).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← integral_const_mul]
  exact (integral_mono (e.const_mul _) h.re (relative_re b r)).trans
    ((Complex.reCLM.integral_comp_comm h).le.trans (Complex.re_le_norm _))

theorem partition_pos (d : EvenBox N) (p : Prices 1 D) (b : 0 ≤ β) (r : Radius N β k u) :
    0 < ‖Z N β k‖ := (mul_pos (norm_pos_iff.mpr (free_nonzero N k))
    (exp_pos _)).trans_le (partition_lower d p b r)

end Near

end SiteCut

#print axioms SiteCut.Near.volume_ge
#print axioms SiteCut.Near.relative_bound
#print axioms SiteCut.Near.loss_bound
#print axioms SiteCut.Near.partition_lower
#print axioms SiteCut.Near.partition_pos

end FiveBox
end YMCS.Marked.FiniteLevel
