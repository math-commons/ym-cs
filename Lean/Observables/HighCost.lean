import HighMarks

/-!
# The spatial and cardinality charges of a high Taylor row
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.HighMarks
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open YMCS.Degrees YMCS.Vertices YMCS.Occurrence
open YMCS.Marked.Rows
open MeasureTheory Real Metric
variable {l : ℕ+} {M : Shape} {n : ℕ} {m H σ : ℝ}
    (s : Scale l m H) (P : Parameters)
    (A : Fin n → HighSeries l M) (q : Fin n → Scaled l M)
    (hσ : 0 ≤ σ)

def price (s : Scale l m H) (P : Parameters) (A : Fin n → HighSeries l M)
    (q : Fin n → Scaled l M) (σ : ℝ) (a : Letter l M n) :=
  exp (8*(((high s A q σ).S a).card+1:ℝ)) * (high s A q σ).charge P a

lemma cardinal {d k : ℕ} (e : k ≤ d) :
    exp (8*((k:ℝ)+1)) * (((scaleHigh s)^d)⁻¹ * highRadius s ^ d) ≤ exp 8 := by
  have u : exp (8*((k:ℝ)+1)) ≤ exp 8 * exp 8 ^ d := by
    rw [← exp_nat_mul,← exp_add,exp_le_exp]
    have b : (k:ℝ) ≤ d := by exact_mod_cast e
    linarith
  have v := positive_high s
  refine (mul_le_mul_of_nonneg_right u
    (mul_nonneg (by positivity) (pow_nonneg (highRadius_pos s).le _))).trans_eq ?_
  rw [highRadius,div_pow]
  field_simp

lemma charge_bound (t : P.r = highRadius s) (a : Letter l M n) :
    price s P A q σ a ≤ exp 8 *
      ((toll hσ (q a.1)).val a.2.val * ‖entry a.2.val (A a.1)‖) := by
  have e : exp (σ*extent q a) = (toll hσ (q a.1)).val a.2.val := by
    simp only [toll,RowSubstitution.w,extent]
    congr 1
    ring
  have z := positive_high s
  unfold price
  simp only [high,Input.charge,t,norm_mul,Complex.norm_real,abs_of_nonneg (SpatialCost.pos _ _),
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ((scaleHigh s)^deg a.2.val)⁻¹),e]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (cardinal s (support_size a.2.val)) (mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _)))
  ring

lemma batch (U : Finset (Live l M)) (i : Fin n) :
    (∑ a ∈ U, ((toll hσ (q i)).val a.val * ‖entry a.val (A i)‖)) ≤ cost (toll hσ (q i)) (A i) := by
  have h := (converges (toll hσ (q i)) (A i)).sum_le_tsum (U.image Subtype.val)
    (fun _ _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))
  rwa [sum_image Subtype.val_injective.injOn] at h

lemma small (t : P.r = highRadius s)
    (r : exp 8 * (∑ i, cost (toll hσ (q i)) (A i)) ≤ 1) :
    YMCS.Marked.Rows.Small (high s A q σ) P := by
  intro F
  let U := F.image Prod.snd
  change ∑ a ∈ F, price s P A q σ a ≤ _
  have sub : F ⊆ univ ×ˢ U := fun a ha => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ ha⟩
  refine (sum_le_sum_of_subset_of_nonneg sub
    (fun a _ _ => mul_nonneg (exp_pos _).le ((high s A q σ).charge_nn P a))).trans ?_
  refine (sum_le_sum (fun a _ => charge_bound s P A q hσ t a)).trans ?_
  rw [← mul_sum,sum_product]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => batch A q hσ U i))
    (exp_pos _).le).trans (r.trans P.hc)

#print axioms cardinal
#print axioms charge_bound
#print axioms batch
#print axioms small

end YMCS.Torus.Vacuum.Slice.HighMarks
