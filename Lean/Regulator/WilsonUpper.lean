import WilsonFaceSum
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

lemma weight_factor {s : ℝ} (p : 0 ≤ s) : Weight (factor s) where
  measurable := (cont_factor s).measurable
  range x := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg p (db x)))⟩
  symmetric x := by rw [factor,factor,Comparison.inverse_charge]

theorem compare_gauge {s : ℝ} (p : 0 ≤ s) (U : Field M) :
    gauge (2*s) U ≤ ∏ x : Tile M, Tile.value (factor s) x U := by
  change _ ≤ ∏ x : Tile M, Real.exp (-(s * allFaces U (Tile.loc x)))
  rw [gauge,← Real.exp_sum,sum_neg_distrib,← mul_sum,Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (total U) p]

/-- Integrate on the original periodic links. This upper bound loses
three one-link powers compared with the lower bound on a tree tube. -/
theorem wilson_upper (a : Wide M) {s : ℝ} (p : 0 ≤ s) :
    (∫ U, gauge (2*s) U ∂prior M) ≤ normal s ^ (2*Fintype.card (Node M)) := by
  have h := weight_factor p
  have u := Tile.order a h
  refine (integral_mono (gauge_integrable _) ?_ (compare_gauge p)).trans_eq (Tile.integral a h)
  exact unit_int (Finset.measurable_prod _ (fun x _ => u.measurable x))
    (fun U => ⟨prod_nonneg (fun x _ => (u.range x U).1),
      prod_le_one (fun x _ => (u.range x U).1) (fun x _ => (u.range x U).2)⟩)

def ball (w : ℝ) (z : SU) : ℝ := if defect z ≤ w then 1 else 0

lemma weight_ball (w : ℝ) : Weight (ball w) where
  measurable := measurable_const.ite (measurableSet_le defect_continuous.measurable
    measurable_const) measurable_const
  range x := by unfold ball; split <;> simp
  symmetric x := by rw [ball,ball,Comparison.inverse_charge]

theorem in_ball {w : ℝ} (U : Field M) (h : 0 < allLinks (ball w) U) :
    ∀ e, defect (U e) ≤ w := by
  intro e
  by_contra d
  have b : allLinks (ball w) U = 0 :=
    prod_eq_zero (mem_univ e) (if_neg d)
  exact h.ne' b

end
end YMCS.Torus.Vacuum.Forest
