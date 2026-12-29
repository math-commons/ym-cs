import WilsonPieces

open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree
noncomputable section
variable {N : Shape}


def kernel (U : Field N) (i : Axis) : Kernel N := Matrix.of (hop U i)

lemma twice (U : Field N) :
    dirac U = 1 + 1 - ∑ i, kernel U i := by
  ext a b
  simp only [dirac,of_apply,Matrix.sub_apply,Matrix.add_apply,one_apply,Matrix.sum_apply,kernel]
  split <;> ring

lemma backward (N : Shape) (i : Axis) (a b : State N) :
    star (trans N i) a b = if move i b = a then seam b.1 i else 0 := by
  simp only [star_eq_conjTranspose,conjTranspose_apply,trans,of_apply,apply_ite star,sign_star,star_zero]

lemma split_hop (N : Shape) (i : Axis) :
    kernel (1 : Field N) i + kernel (1 : Field N) i =
    (trans N i + star (trans N i)) - drift N i := by
  rw [drift,odd,sub_mul,(pass i (spin_comm N (gamma i) i) :
    Commute (star (trans N i)) (G N i)).eq]
  ext ⟨x,c,s⟩ ⟨y,d,t⟩
  simp only [kernel,of_apply,hop,shift,Pi.one_apply,Matrix.add_apply,Matrix.sub_apply,
    left,right,backward,one_apply]
  simp only [trans,move,G,spin,of_apply,Prod.mk.injEq]
  simp only [show (1 : SU).val = 1 from rfl, one_apply,apply_ite star,star_mul,sign_star,star_zero,star_one,
    eq_comm (a := d) (b := c),eq_comm (a := t) (b := s)]
  simp only [ite_and,ite_mul,mul_ite,mul_zero,zero_mul,eq_comm (a := x) (b := step y i)]
  by_cases u : step x i = y <;> by_cases v : step y i = x <;> by_cases w : c = d <;>
    simp [u,v,w] <;> split_ifs <;> ring

def evenPart (N : Shape) : Kernel N := (∑ i, lap N i) - (1 + 1)
def oddPart (N : Shape) : Kernel N := ∑ i, drift N i

theorem stencil (N : Shape) :
    dirac (1 : Field N) + dirac (1 : Field N) = evenPart N + oddPart N := by
  rw [twice,sub_add_sub_comm,← Finset.sum_add_distrib,evenPart,oddPart]
  simp_rw [split_hop,lap_eq]
  simp only [Fin.sum_univ_three]
  abel


end
end YMCS.Torus.WilsonFree
