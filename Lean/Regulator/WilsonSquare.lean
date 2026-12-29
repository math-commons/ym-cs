import FreeStencil

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}


lemma square_split (N : Shape) :
    star (dirac (1 : Field N) + dirac (1 : Field N)) * (dirac (1 : Field N) + dirac (1 : Field N)) =
    evenPart N * evenPart N - oddPart N * oddPart N := by
  have h : Commute (evenPart N) (oddPart N) := by
    unfold evenPart oddPart
    refine Commute.sub_left ?_ ((Commute.one_left _).add_left (Commute.one_left _))
    exact Commute.sum_left _ _ _ fun i _ => Commute.sum_right _ _ _ fun j _ => comm_drift N i j
  have hs : star (evenPart N) = evenPart N := by
    simp only [evenPart,star_sub,star_add,star_one,star_sum,star_lap]
  have ht : star (oddPart N) = -oddPart N := by
    simp only [oddPart,star_sum,star_drift,sum_neg_distrib]
  rw [stencil,star_add,hs,ht,add_mul,mul_add,mul_add,h.eq,neg_mul,neg_mul]
  abel

lemma lap_cross (N : Shape) (i j : Axis) :
    lap N i * lap N j = star (dif N i * dif N j) * (dif N i * dif N j) := by
  have h : Commute (lap N i) (star (dif N j)) := by
    rw [dif,star_sub,star_one]
    exact (Commute.one_right _).sub_right (pass j (pass_lap i (trans_comm N i j)).symm).symm
  rw [star_mul,← mul_assoc,mul_assoc (star (dif N j))]
  change _ = star (dif N j) * lap N i * dif N j
  rw [← h.eq,mul_assoc]
  rfl

lemma odd_square (N : Shape) :
    oddPart N * oddPart N =
      drift N 0 * drift N 0 + drift N 1 * drift N 1 + drift N 2 * drift N 2 := by
  simp only [oddPart,Fin.sum_univ_three,add_mul,mul_add]
  rw [drift_pair N 1 0 (by decide),drift_pair N 2 0 (by decide),drift_pair N 2 1 (by decide)]
  abel

lemma even_square (N : Shape) :
    evenPart N * evenPart N =
    (4 : ℕ) • (1 : Kernel N) +
    (2 : ℕ) • (lap N 0 * lap N 1 + lap N 0 * lap N 2 + lap N 1 * lap N 2) +
    ((lap N 0 * lap N 0 - (4 : ℕ) • lap N 0) + (lap N 1 * lap N 1 - (4 : ℕ) • lap N 1) +
      (lap N 2 * lap N 2 - (4 : ℕ) • lap N 2)) := by
  simp only [evenPart,Fin.sum_univ_three,sub_mul,mul_sub,add_mul,mul_add,one_mul,mul_one]
  rw [(comm_lap N 1 0).eq,(comm_lap N 2 0).eq,(comm_lap N 2 1).eq]
  abel

def mixed (N : Shape) (i j : Axis) := dif N i * dif N j

theorem square (N : Shape) :
    star (dirac (1 : Field N) + dirac (1 : Field N)) * (dirac (1 : Field N) + dirac (1 : Field N)) =
    (4 : ℕ) • (1 : Kernel N) +
    (2 : ℕ) • (star (mixed N 0 1) * mixed N 0 1 + star (mixed N 0 2) * mixed N 0 2 +
      star (mixed N 1 2) * mixed N 1 2) := by
  have e (i : Axis) : lap N i * lap N i - (4 : ℕ) • lap N i = drift N i * drift N i :=
    sub_eq_iff_eq_add.mpr ((sub_eq_iff_eq_add.mp (drift_square N i)).trans (add_comm _ _))
  rw [square_split,even_square,odd_square,e,e,e,add_sub_cancel_right]
  rw [lap_cross N 0 1,lap_cross N 0 2,lap_cross N 1 2]
  rfl


end
end YMCS.Torus.WilsonFree
