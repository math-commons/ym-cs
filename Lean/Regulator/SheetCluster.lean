import SheetWalk
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned Conditioning
namespace Sheets

variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}
    {proj : I → J} {d : ℕ} {z : E} {x : I → E}
variable [Fintype I] [InnerProductSpace ℝ E] {A : Cover I J N}

lemma distant (t : Tame A b R P H) (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2))
    {i : I} {S : Finset I} (sep : ∀ j ∈ S, N ≤ A.d i j) :
    ∑ j ∈ S, (4*R^2)*H i j ≤ 2*exp (-(b*N/2)) := by
  have q : exp (b*N)*(∑ j ∈ S, H i j) ≤ 1/2 := by
    rw [mul_sum]
    refine le_trans (sum_le_sum (s := S) (g := fun j => exp (b*A.d i j)*H i j)
      fun j e => mul_le_mul_of_nonneg_right (exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (sep j e) hb)) (t.pos i j)) ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun j _ _ =>
      mul_nonneg (exp_pos _).le (t.pos i j))).trans ((t.row i).trans (by norm_num))
  have f := mul_le_mul_of_nonneg_right q (exp_pos (-(b*N/2))).le
  rw [mul_right_comm,← exp_add,show b*N+-(b*N/2) = b*N/2 by ring] at f
  rw [← mul_sum]
  linarith only [f,mul_le_mul_of_nonneg_right cap (sum_nonneg (s := S)
    (fun j _ => t.pos i j))]

def bump (P : (I → E) → ℝ) (i : I) (z : E) (x : I → E) :=
  P (update x i z) - P x

lemma cluster (t : Tame A b R P H) (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2))
    (hx : x ∈ box I R) (hz : z ∈ closedBall (0:E) R)
    {i : I} {S : Finset I} (n : i ∉ S) (same : ∀ j ∈ S, A.proj i = A.proj j) :
    |bump P i z (paint x z S) - bump P i z x| ≤ 2*exp (-(b*N/2)) := by
  have far (j) (hj : j ∈ S) : i ≠ j := by rintro rfl; exact n hj
  have q := distant t hb cap (fun j hj => A.sep i j (same j hj) (far j hj))
  let f (B) := bump P i z (paint x z B)
  have w : ∀ T ⊆ S, ∀ j ∈ S, j ∉ T → |f (insert j T) - f T| ≤ (4*R^2)*H i j := by
    intro B _ j e _
    let y := paint x z B
    have hy : y ∈ box I R := painted hx hz B
    unfold f bump
    rw [add_site]
    refine le_trans (le_of_eq ?_) ((t.mixed y hy i j (far j e) z hz z hz).trans ?_)
    · unfold y
      congr 1
      ring
    rw [mul_assoc]
    have m := mul_le_mul (diam hz (hy i)) (diam hz (hy j)) dist_nonneg
      (dist_nonneg.trans (diam hz (hy i)))
    exact (mul_le_mul_of_nonneg_left m (t.pos i j)).trans_eq (by ring)
  have m := (walk (a := fun j => (4*R^2)*H i j) w (Finset.Subset.refl S)).trans q
  simpa only [f,blank] using m

end Sheets
end YMCS.Gibbs
end
