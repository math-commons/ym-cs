import MirrorCharge
/-!
# Dense patterns compensate the entire normalization cost of charged marks
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

variable {c D : ℝ} {a : ℝ → ℝ}
open BulkFree

lemma Charge.score_bound (v : Charge β c a) (b : 0 ≤ β) (k : ℤ) (s : Pattern N) :
    score β k true a s ≤
      exp (-(c*count s)) * (price N k * (∫ U, Torus.gauge (β/2) U ∂prior N)) := by
  unfold score amplitude
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (((gauge_integrable _).const_mul _).const_mul _) (ae_of_all _ fun U => ?_)
  dsimp only
  have z : 0 ≤ weighted β true a s U :=
    mul_nonneg (gauge_pos _ _).le (prod_nn _ v.lo _ _)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg z,mul_left_comm (exp _)]
  exact mul_le_mul ((determinant_size N k).bound U) (v.weight b s U) z (determinant_size N k).nn

def Funded (N : Shape) (β : ℝ) (k : ℤ) (D c : ℝ) : Prop :=
  0 ≤ c ∧ (fee k D/2 - 9/2)*volume N + (9/2)*log β ≤ c * (volume N/2)

lemma fund (p : Prices 1 D) (k : ℤ) (h : log β ≤ volume N) :
    Funded N β k D (fee k D) := ⟨fee_nn p k,by linarith⟩

lemma fund_all (p : Prices 1 D) (k : ℤ) (b : 1 ≤ β) (N : Shape) :
    Funded N β k D (fee k D + 9*log β/volume N) := by
  have v : 0 < volume N := by
    unfold BulkFree.volume
    exact_mod_cast Fintype.card_pos (α:=Site N)
  refine ⟨add_nonneg (fee_nn p k) (div_nonneg (mul_nonneg (by norm_num)
    (Real.log_nonneg b)) v.le),?_⟩
  rw [add_mul,← mul_div_assoc,← mul_div_assoc,div_mul_cancel₀ _ v.ne']
  linarith

theorem Charge.score_le (d : EvenBox N) (p : Prices 1 D) (b : 4 ≤ β)
    (w : Funded N β k D c) (v : Charge β c a) (s : Pattern N) :
    score β k true a s ≤ ‖Z N β k‖ := by
  refine reduce_dense d β k v.cont v.lo (fun u hu => ?_) s
  have z : volume N ≤ 2 * (count u:ℝ) := by unfold BulkFree.volume; exact_mod_cast hu
  refine (v.score_bound (by linarith) k u).trans ?_
  refine (mul_le_mul_of_nonneg_left (pressure d p b k) (exp_pos _).le).trans ?_
  rw [← mul_assoc,← Real.exp_add]
  refine mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr ?_)
  linarith only [w.2,mul_le_mul_of_nonneg_left z w.1]

#print axioms Charge.score_bound
#print axioms fund
#print axioms fund_all
#print axioms Charge.score_le

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
