import BoundMarks

/-!
# The same row allowance with every low power retained
-/
set_option autoImplicit false
open Filter Topology Finset
open scoped ComplexConjugate Classical
noncomputable section
namespace YMCS.Torus.Vacuum.Slice.BoundMarks
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree
open YMCS.Degrees YMCS.Vertices YMCS.Occurrence
open YMCS.Marked.Rows
open MeasureTheory Real Metric
variable {l : ℕ+} {M : Shape} {n : ℕ} {m H σ : ℝ}
    (s : Scale l m H) (P : Parameters)
    {J : Type} (p : J → Point (fine l M) 1)
    (A : Fin n → A (TwoFields.Key l M J)) (q : Fin n → Site (fine l M))
open TwoFields (Key low combined whereAt joint_unit)

def price (a : Letter l M J n) :=
  exp (8*(((high s p A q).S a).card+1:ℝ)) * (high s p A q).charge P a

lemma charge_bound (t : P.r = highRadius s) (a : Letter l M J n) :
    price s P p A q a ≤ exp 8 *
      ((toll s p (q a.1)).val a.2.val * ‖entry a.2.val (A a.1)‖) := by
  have e : exp (rateOut s*extent p q a) = (toll s p (q a.1)).val a.2.val := by
    simp only [toll,RowSubstitution.w,extent]
    unfold rateOut positions
    congr 1
    field_simp
  have z := positive_high s
  unfold price
  simp only [high,Input.charge,t,norm_mul,Complex.norm_real,abs_of_nonneg (SpatialCost.pos _ _),
    norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < ((scaleHigh s)^deg (TwoFields.high a.2.val))⁻¹),e]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (HighMarks.cardinal s (support_size (TwoFields.high a.2.val))) (mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _)))
  ring

lemma batch (U : Finset (Live l M J)) (i : Fin n) :
    (∑ a ∈ U, ((toll s p (q i)).val a.val * ‖entry a.val (A i)‖)) ≤ cost (toll s p (q i)) (A i) := by
  have h := (converges (toll s p (q i)) (A i)).sum_le_tsum (U.image Subtype.val)
    (fun _ _ => mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _))
  rwa [sum_image Subtype.val_injective.injOn] at h

lemma small (t : P.r = highRadius s)
    (r : exp 8 * (∑ i, cost (toll s p (q i)) (A i)) ≤ 1) :
    YMCS.Marked.Rows.Small (high s p A q) P := by
  intro F
  let U := F.image Prod.snd
  change ∑ a ∈ F, price s P p A q a ≤ _
  have sub : F ⊆ univ ×ˢ U := fun a ha => mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ ha⟩
  refine (sum_le_sum_of_subset_of_nonneg sub
    (fun a _ _ => mul_nonneg (exp_pos _).le ((high s p A q).charge_nn P a))).trans ?_
  refine (sum_le_sum (fun a _ => charge_bound s P p A q t a)).trans ?_
  rw [← mul_sum,sum_product]
  exact (mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => batch s p A q U i))
    (exp_pos _).le).trans (r.trans P.hc)

#print axioms charge_bound
#print axioms batch
#print axioms small

end YMCS.Torus.Vacuum.Slice.BoundMarks
