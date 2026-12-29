import TreeConstants

open Finset
open scoped ComplexConjugate
namespace YMCS.Torus.Schur
open YMCS.TreeQuotient YMCS.FourierMinimum YMCS.Torus.Cells
noncomputable section
open scoped Classical
variable {M : Shape} {l : ℕ+}


namespace Estimate
open Prediction

lemma nn_faces (u : Angle M) : 0 ≤ faces u := div_nonneg
  (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
    Complex.normSq_nonneg _) (by norm_num)

lemma nn_links (u : Angle M) : 0 ≤ Schur.links u :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => Complex.normSq_nonneg _

/-- Uniform spectral bounds of the raw tree Hessian in units of β
at the fine end of one step. Only l, τ enter the constants. -/
theorem free (l : ℕ+) {τ : ℝ} (ht : 0 < τ) :
    ∃ c K : ℝ, 0 < c ∧ 0 < K ∧ ∀ (M : Shape) (β : ℝ) (C : Cov (fine l M)),
      Orbit τ (fine l M) β C → ∀ u : Angle (fine l M), (grid l M).slice u →
        c * (β * Schur.links u) ≤ block β τ C 0 u ∧
        block β τ C 0 u ≤ K * (β * Schur.links u) := by
  obtain ⟨A,ha,control⟩ := control_all l
  obtain ⟨P,hp,pred⟩ := prediction_constant l
  obtain ⟨D,hd,face⟩ := faces_constant
  let t := 1 / ((l.val:ℝ) * τ)
  have nl : (0:ℝ) < l.val := by exact_mod_cast l.property
  have nt : 0 < t := by unfold t; positivity
  have nc := floor_pos ht
  have nk := ceil_pos ht
  let m := min (floorMetric τ) t
  have nm : 0 < m := lt_min nc nt
  refine ⟨m / A,1 + ceilMetric τ * D + t * P,by positivity,by positivity,?_⟩
  intro M β C r u hu
  have hb := (Schur.history (r.history ht)).1
  let v := (grid l M).full u
  have fn := nn_faces u
  have l0 := nn_links u
  have v0 := nn_links v
  constructor
  · refine le_trans ?_ (r.high ht u)
    rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ hb.le
    refine (mul_le_mul_of_nonneg_left (control M u hu) (div_pos nm ha).le).trans ?_
    rw [← mul_assoc,div_mul_cancel₀ _ ha.ne',mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) fn)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) v0)
  · rw [block,zero_sub,show Schur.links (-v) = Schur.links v by simp [Schur.links]]
    have b := mul_le_mul_of_nonneg_left (face _ u) (mul_pos nk hb).le
    have a := mul_le_mul_of_nonneg_left (pred _ u) (mul_pos hb nt).le
    have d : β / l.val / τ = β * t := by unfold t; ring
    rw [d]
    change value β C u + β * t * Schur.links v ≤ _
    have p := (r.wilson ht u).2
    unfold v
    linarith only [p,b,a,mul_nonneg hb.le l0]

end Estimate

end
end YMCS.Torus.Schur
