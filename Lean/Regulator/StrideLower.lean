import StrideCross
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}


lemma two_squares (h : star H*H = 1) (l : star L*L = 1) :
    sqr (1-H-L) = 1 + cross H L := by
  simp only [sqr,cross,star_sub,star_one]
  calc
    _ = 1 + ((1-star H)*(1-L) + (1-star L)*(1-H)) + (star H*H-1) + (star L*L-1) := by
      noncomm_ring
    _ = _ := by rw [h,l,sub_self,add_zero,add_zero]

lemma three_squares (s : star S*S = 1) (H L : Kernel N) :
    sqr (1-S+(1-H-L)) = sqr (1-H-L) + cross S H + cross S L := by
  simp only [sqr,cross,star_add,star_sub,star_one]
  calc
    _ = (1-star H-star L)*(1-H-L) + ((1-star S)*(1-H)+(1-star H)*(1-S)) +
      ((1-star S)*(1-L)+(1-star L)*(1-S)) + (star S*S-1) := by noncomm_ring
    _ = _ := by rw [s,sub_self,add_zero]

lemma transverse_lower (h : star H*H = 1) (l : star L*L = 1) (p : Pair H L)
    (x : Vec N) : ‖x‖ ≤ ‖act (1-H-L) x‖ := by
  have g := congrArg (quadratic x) (two_squares h l)
  rw [sqr,adjoint_sq,add_q,one_q] at g
  nlinarith only [g,cross_pos h l p x,norm_nonneg x,norm_nonneg (act (1-H-L) x)]

lemma full_lower (s : star S*S = 1) (h : star H*H = 1) (l : star L*L = 1)
    (p : Pair S H) (q : Pair S L) (x : Vec N) :
    ‖act (1-H-L) x‖ ≤ ‖act (1-S+(1-H-L)) x‖ := by
  have g := congrArg (quadratic x) (three_squares s H L)
  rw [add_q,add_q,sqr,sqr,adjoint_sq,adjoint_sq] at g
  nlinarith only [g,cross_pos s h p x,cross_pos s l q x,
    norm_nonneg (act (1-H-L) x),norm_nonneg (act (1-S+(1-H-L)) x)]
end
end YMCS.Torus.WilsonFree.Layers
