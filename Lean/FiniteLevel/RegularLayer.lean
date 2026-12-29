import SpinTransport
/-!
# Wilson slice covariance at an invertible pivot
Keep the full determinant factor multiplying every exterior sector.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Transport
open Matrix Torus.Bridge WilsonSlice
open scoped ComplexOrder MatrixOrder ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I] {R A B C D : Mat I}

lemma Carries.blocks (h : Carries R A B) (g : Carries R C D) (p : Special R)
    (a : IsUnit A) (b : IsUnit B) :
    SliceWeight.free (top D) (bottom I) B * rotation Rᴴ =
    rotation Rᴴ * SliceWeight.free (top C) (bottom I) A := by
  have v := h.inverse a b
  have w := g.star p
  rw [transfer,transfer,rotation,conjTranspose_conjTranspose,fromBlocks_multiply,fromBlocks_multiply]
  simp only [Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add]
  congr 1
  · exact (v.product g).negative
  · exact (w.product v).negative
  exact ((w.product v).product g).sum h

lemma Carries.determinant (h : Carries R A B) (p : Special R) :
    B.det = A.det := by
  have d := congrArg Matrix.det (show B*R = R*A from h)
  simpa [det_mul,p.det] using d

theorem regular (h : Carries R A B) (g : Carries R C D) (p : Special R)
    (a : IsUnit A) (b : IsUnit B) :
    layer B D * turn Rᴴ = turn Rᴴ * layer A C := by
  simp only [layer,turn,← blockDiagonal'_mul,SliceWeight.factor _ _ _ A a,
    SliceWeight.factor _ _ _ B b,Matrix.smul_mul,Matrix.mul_smul,← Fock.multiply,
    h.blocks g p a b,h.determinant p]

end Transport

#print axioms Transport.Carries.blocks
#print axioms Transport.Carries.determinant
#print axioms Transport.regular

end FiveBox
end YMCS.Marked.FiniteLevel
