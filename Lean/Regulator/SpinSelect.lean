import WilsonSingular
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

lemma cancel_twice (e : A + A = B + B) : A = B := by
  have h := congrArg ((1/2:ℂ) • ·) e
  rwa [← two_smul ℂ,← two_smul ℂ,smul_smul,smul_smul,one_div,inv_mul_cancel₀
    (by norm_num),one_smul,one_smul] at h

def choose (E A B : Kernel N) := A*E + B*(1-E)

lemma select_mul (e : E*E = E) (m : Commute E S) (n : Commute E H) (A B : Kernel N) :
    choose E A B * choose E S H = choose E (A*S) (B*H) := by
  have p : (1-E)*E = 0 := by rw [sub_mul,one_mul,e,sub_self]
  have q : E*(1-E) = 0 := by rw [mul_sub,mul_one,e,sub_self]
  have u : (1-E)*(1-E) = (1-E) := by rw [mul_sub,mul_one,p,sub_zero]
  have v := (Commute.one_left S).sub_left m
  have w := (Commute.one_left H).sub_left n
  simp only [choose,add_mul,mul_add,mul_assoc,← mul_assoc E S,
    ← mul_assoc E H,← mul_assoc (1-E) S,← mul_assoc (1-E) H,
    m.eq,n.eq,v.eq,w.eq]
  simp only [e,p,q,u,mul_zero,zero_add,add_zero]

lemma select_pow (e : E*E = E) (m : Commute E S) (n : Commute E H) (k : ℕ) :
    (choose E S H)^k = choose E (S^k) (H^k) := by
  induction k with
  | zero => simp [choose]
  | succ k ih => rw [pow_succ,ih,select_mul e m n,pow_succ,pow_succ]

lemma select_star (a : star E = E) (m : Commute E (star S)) (n : Commute E (star H)) :
    star (choose E S H) = choose E (star S) (star H) := by
  rw [choose,star_add,star_mul,star_mul,star_sub,star_one,a,m.eq,
    ((Commute.one_left _).sub_left n).eq,choose]
end
end YMCS.Torus.WilsonFree.Layers
