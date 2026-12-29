import CellResidual

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


namespace Estimate
open Prediction

theorem control_all (l : ℕ+) :
    ∃ K : ℝ, 0 < K ∧ ∀ M (u : Angle (fine l M)), (grid l M).slice u →
      Schur.links u ≤ K * (faces u + Schur.links ((grid l M).full u)) := by
  choose C hn h using fun (i : Axis) (r : Residue l) => at_corners (error_bound r i) l
  let A := ∑ i, ∑ r, 2 * C i r
  let B := (Fintype.card (Residue l):ℝ) * 2
  have ha : 0 ≤ A := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    mul_nonneg (by norm_num) (hn _ _)
  have hb : 0 ≤ B := by unfold B; positivity
  refine ⟨1+A+B,by positivity,fun M u hu => ?_⟩
  let v := (grid l M).full u
  let E (i : Axis) (p : Residue l × Site M) :=
    2 * Complex.normSq (error p.1 i _ u (start l p.2)) + 2 * Complex.normSq (v p.2 i)
  have step (i : Axis) : ∑ x, Complex.normSq (u x i) ≤
      (∑ r, 2*C i r)*faces u + B * ∑ y, Complex.normSq (v y i) := by
    have nn (p) : 0 ≤ E i p := add_nonneg
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
      (mul_nonneg (by norm_num) (Complex.normSq_nonneg _))
    refine (sum_le_sum fun x _ => link_each hu x i).trans
      ((count _ (cell_inj l M) (E i) nn).trans ?_)
    rw [Fintype.sum_prod_type]
    simp only [E,sum_add_distrib,← mul_sum,sum_const,card_univ,nsmul_eq_mul]
    unfold B
    rw [mul_comm (Fintype.card (Residue l):ℝ) 2,mul_assoc,mul_assoc,sum_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (sum_le_sum fun r _ =>
      h i r M u) (by norm_num)) le_rfl
  have e := sum_le_sum (s := univ) fun i _ => step i
  rw [sum_add_distrib,← sum_mul,← mul_sum] at e
  have f0 : 0 ≤ faces u := div_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => Complex.normSq_nonneg _) (by norm_num)
  have v0 : 0 ≤ Schur.links v := sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _
  refine e.trans ?_
  change A * faces u + B * Schur.links v ≤ (1+A+B)*(faces u + Schur.links v)
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (by linarith) f0)
    (mul_le_mul_of_nonneg_right (by linarith) v0)

theorem prediction_constant (l : ℕ+) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M (u : Angle (fine l M)),
      Schur.links ((grid l M).full u) ≤ K * Schur.links u := by
  choose C hn h using fun i => at_corners (mean_link l i) l
  refine ⟨∑ i, C i,sum_nonneg fun _ _ => hn _,fun M u => ?_⟩
  rw [sum_mul]
  exact sum_le_sum fun i _ => h i M u

theorem faces_constant :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ M (u : Angle M), faces u ≤ K * Schur.links u := by
  have f (i j : Axis) : Controlled linkCost (fun M u x => curl (d M) u x i j) := by
    have a := line_bound [(i,false),(j,false)]
    have b := line_bound [(j,false),(i,false)]
    exact (a.add (b.scale (-1))).change (fun M u x => by
      simp [line,path,curl,signed,edge]; ring)
  choose C hn h using f
  refine ⟨(∑ i, ∑ j, C i j) / 2,div_nonneg
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => hn _ _) (by norm_num),fun M u => ?_⟩
  rw [faces,div_mul_eq_mul_div]
  simp only [sum_mul]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => sum_le_sum fun j _ =>
    h i j M u) (by norm_num)

end Estimate

end
end YMCS.Torus.Schur
