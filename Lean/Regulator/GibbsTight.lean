import GibbsCross
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Conditioning Function
variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}

variable {proj : I → J}


variable [InnerProductSpace ℝ E]

def Tight (R : ℝ) (P : (I → E) → ℝ) : Prop :=
  ∀ x ∈ box I R, ∀ i, ∀ z ∈ closedBall (0:E) R, ∀ w ∈ closedBall (0:E) R,
    P (update x i z)+P (update x i w)-2*P (update x i (mid w z)) ≤ dist z w^2/16

lemma mid_dist (z w : E) : dist z (mid w z) = dist z w/2 := by
  rw [dist_eq_norm,dist_eq_norm,mid,
    show z-(2:ℝ)⁻¹ • (z+w) = (2:ℝ)⁻¹ • (z-w) by module,norm_smul,
    Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2⁻¹)]
  ring

variable [DecidableEq J]

lemma Pairing.bent (s : Pairing proj) (symm : s.Symmetric R P)
    (t : Tight R P) (q : Mixed R P H) (p : ∀ i j, H i j ≤ 1/1024)
    (y : J → E) (hy : y ∈ box J R) (j : J) :
    Bent R (sectionAt (lower proj P) j y) := by
  obtain ⟨i,rfl⟩ := s.onto j
  intro z hz w hw
  let m := mid w z
  let v := update y (proj i) m
  have hv : v ∈ box J R := inside hy _ (mid_mem hz hw)
  have a := (abs_le.mp (s.diagonal symm q i hv hz)).2
  have b := (abs_le.mp (s.diagonal symm q i hv hw)).2
  have c := t _ (pull_in hv proj) i z hz w hw
  have u : v (proj i) = m := update_self ..
  have h : dist z m = dist z w/2 := mid_dist _ _
  have k : dist w m = dist z w/2 := by
    rw [show m = mid z w by simp [m,mid,add_comm],mid_dist,dist_comm]
  rw [u,h] at a
  rw [u,k] at b
  have x : update (pull proj v) i (mid w z) = pull proj v := by
    rw [show mid w z = pull proj v i from u.symm,update_eq_self]
  rw [x] at c
  unfold sectionAt at a b ⊢
  have e : update v (proj i) z = update y (proj i) z := update_idem ..
  have f : update v (proj i) w = update y (proj i) w := update_idem ..
  rw [e] at a
  rw [f] at b
  change _ + _ - 2*lower proj P v ≤ _
  linarith only [a,b,c,sq_nonneg (dist z w),mul_le_mul_of_nonneg_right (p (s.swap i) i) (sq_nonneg (dist z w))]

end YMCS.Gibbs
end
