import StridePair
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

def sqr (A : Kernel N) := star A * A

def cross (S H : Kernel N) :=
  star (1-S)*(1-H) + star (1-H)*(1-S)

lemma pair_squares (s : star S*S = 1) (h : star H*H = 1) (e : Pair S H) :
    cross S H + cross S H = sqr ((1-H)*(1-S)) := by
  have w : star S * (H+star H) * S = H + star H := by
    rw [mul_assoc,← e.even.eq,← mul_assoc,s,one_mul]
  have z : star (1-H)*(1-H) = 1+1-(H+star H) := by
    rw [star_sub,star_one,sub_mul,mul_sub,mul_sub,h]
    noncomm_ring
  rw [sqr,star_mul,← mul_assoc,mul_assoc _ (star (1-H)),z,cross,star_sub,
    star_sub,star_one]
  calc
    _ = (1-star S)*(1+1-(H+star H))*(1-S) +
      (star S*(H-star H) - (H-star H)*S) +
      (star S*(H+star H)*S - (H+star H)) + (1-star S*S) + (1-star S*S) := by
        noncomm_ring
    _ = _ := by rw [w,e.odd,s,sub_self,sub_self,sub_self,add_zero,add_zero,add_zero,add_zero]

lemma cross_pos (s : star S*S = 1) (h : star H*H = 1) (e : Pair S H)
    (x : Vec N) : 0 ≤ quadratic x (cross S H) := by
  have g := congrArg (quadratic x) (pair_squares s h e)
  rw [add_q,sqr,adjoint_sq] at g
  linarith only [g,sq_nonneg ‖act ((1-H)*(1-S)) x‖]
end
end YMCS.Torus.WilsonFree.Layers
