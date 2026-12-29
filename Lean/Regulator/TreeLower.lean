import TreeAveraging
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

variable {f : SU → ℝ}

lemma orbit_upper (a : Wide M) (h : Weight f) (U : Field M) :
    (∫ g, allLinks f (rotate g U) ∂law (Site M)) ≤
      (∫ z, f z ∂haar)^Fintype.card (Node M) := by
  have e := Node.order a h U
  rw [← card_univ,← product e]
  have left := unit_int (μ := law (Site M)) ((all_meas h).comp (rotate_meas.comp
      (measurable_id.prodMk (measurable_const (a := U))))) (fun _ => all_bounds h _)
  have right : Integrable (fun g => ∏ i, Node.atEdge f U i g) (law (Site M)) := by
    refine unit_int (Finset.measurable_prod _ (fun i _ => e.measurable i)) ?_
    intro g
    exact ⟨prod_nonneg (fun i _ => (e.range i g).1),
      prod_le_one (fun i _ => (e.range i g).1) (fun i _ => (e.range i g).2)⟩
  refine (integral_mono left right ?_)
  intro g
  have t : (∏ i : Node M, Node.atEdge f U i g) =
      ∏ k ∈ univ.image Node.pick, f (rotate g U k) := by
    rw [prod_image Node.inject.injOn]
    rfl
  dsimp only
  rw [t]
  exact prod_le_prod_of_subset_of_le_one (subset_univ _)
    (fun _ _ => (h.range _).1) (fun _ _ _ => (h.range _).2)

lemma orbit_total (M : Shape) (h : Weight f) :
    (∫ U : Field M, ∫ g, allLinks f (rotate g U) ∂law (Site M) ∂prior M) =
      (∫ z, f z ∂haar)^Fintype.card (Site M × Axis) := by
  have b := unit_int (μ := (law (Site M)).prod (prior M))
    ((all_meas h).comp rotate_meas) (fun _ => all_bounds h _)
  have e (g : Frames M) : (∫ U, allLinks f (rotate g U) ∂prior M) =
      ∫ U, allLinks f U ∂prior M := by
    have r := rotations g
    have j := integral_map r.measurable.aemeasurable
      ((all_meas h).aestronglyMeasurable (μ := Measure.map (rotate g) (prior M)))
    rw [r.map_eq] at j
    exact j.symm
  rw [← integral_integral_swap (f := fun g U => allLinks f (rotate g U)) b]
  simp only [e,integral_const,probReal_univ,one_smul]
  exact integral_fintype_prod_eq_pow f

lemma volume_count (M : Shape) : Fintype.card (Site M × Axis) =
    Fintype.card (Node M) + (2 * Fintype.card (Site M) + 1) := by
  rw [Fintype.card_prod,show Fintype.card Axis = 3 by simp [Axis]]
  have := Node.count M
  omega

theorem tree_lower (a : Wide M) (h : Weight f) (p : 0 < ∫ z, f z ∂haar)
    {F : Field M → ℝ} {d : ℝ} (int : Integrable F (prior M))
    (u : ∀ U, 0 ≤ F U) (g : ∀ k U, F (rotate k U) = F U)
    (v : ∀ U, 0 < allLinks f U → d ≤ F U) :
    d * (∫ z, f z ∂haar)^(2 * Fintype.card (Site M)+1) ≤ ∫ U, F U ∂prior M := by
  have b := unit_int (μ := (law (Site M)).prod (prior M))
    ((all_meas h).comp rotate_meas) (fun _ => all_bounds h _)
  apply le_of_mul_le_mul_right _ (pow_pos p (Fintype.card (Node M)))
  rw [mul_assoc,mul_comm (_ ^ _) (_ ^ _),← pow_add,← volume_count,← orbit_total M h,
    ← integral_const_mul,← integral_mul_const]
  refine integral_mono (b.integral_prod_right.const_mul _) (int.mul_const _) fun U => ?_
  have x := unit_int (μ := law (Site M)) ((all_meas h).comp
    (rotate_meas.comp (measurable_id.prodMk (measurable_const (a := U))))) (fun _ => all_bounds h _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (orbit_upper a h U) (u U))
  rw [← integral_const_mul,← integral_const_mul]
  refine integral_mono (x.const_mul _) (x.const_mul _) fun k => ?_
  rcases (all_bounds h (rotate k U)).1.eq_or_lt with z|z
  · simp only [← z,mul_zero,le_refl]
  have e := v (rotate k U) z
  rw [g] at e
  exact mul_le_mul_of_nonneg_right e z.le

end
end YMCS.Torus.Vacuum.Forest
