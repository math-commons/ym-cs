import WilsonPath
import NilDet
open Matrix Finset Polynomial
open scoped Classical
namespace YMCS.WilsonPath
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]

variable {P S A : Matrix I I ℂ} {m : ℕ}
    (hm : 0 < m) (proj : P*P = P) (ac : P*A = A*P) (seam : P*S^m = S^m*P)
    (disjoint : ∀ r < m, r ≠ 0 → P*S^r*P = 0)
    (nil : ((1-P)*S)^m = 0)

def collectRows (P S : Matrix I I ℂ) (m : ℕ) := ∑ r ∈ range m, P*S^r

include hm proj disjoint in
lemma left_det : (1-P + collectRows P S m).det = 1 := by
  let R := collectRows P S m
  have h : R * P = P := by
    unfold R collectRows
    rw [sum_mul, sum_eq_single_of_mem 0 (mem_range.mpr hm)]
    · rw [pow_zero, mul_one, proj]
    · exact fun i hi hne => disjoint _ (mem_range.mp hi) hne
  have q : (1-P) * R = 0 := by
    unfold R collectRows
    rw [mul_sum]
    exact sum_eq_zero fun i _ => by rw [← mul_assoc,sub_mul,one_mul,proj,sub_self,zero_mul]
  have e : 1-P + R = 1+R*(1-P) := by rw [mul_sub,mul_one,h,add_sub_left_comm,add_comm]
  rw [e]
  apply nil_det_plus
  exact ⟨2,by rw [sq,mul_assoc,← mul_assoc (1-P),q,zero_mul,mul_zero]⟩

include hm proj ac seam disjoint in
lemma eliminate :
    (1-P + collectRows P S m) * (1-S+P*A) =
      (1 + P*(A-S^m)) * (1-(1-P)*S) := by
  rw [add_mul,collectRows,retained P S A hm proj ac seam disjoint]
  have a : P*(A-S^m)*(1-P) = 0 := by
    rw [mul_sub P,ac,seam,sub_mul, mul_assoc,mul_assoc,
       mul_sub P,mul_one,proj,sub_self,mul_zero,mul_zero,sub_zero]
  rw [mul_sub (1+_),mul_one,add_mul 1 _ ((1-P)*S),one_mul,← mul_assoc _ (1-P) S,a,
    zero_mul,add_zero,mul_add,← mul_assoc (1-P),sub_mul 1 P P,
    one_mul,proj,sub_self,zero_mul,add_zero,mul_sub,mul_one,add_mul,sub_mul,
    one_mul,sub_mul 1 (S^m),one_mul,← ac,← seam,mul_sub]
  abel

include hm proj ac seam disjoint nil in
theorem open_det : (1-S+P*A).det = (1 + P*(A-S^m)).det := by
  have e := congrArg Matrix.det (eliminate hm proj ac seam disjoint)
  rw [det_mul,det_mul,left_det hm proj disjoint,nil_det ⟨m,nil⟩,one_mul,mul_one] at e
  exact e
end
end YMCS.WilsonPath
