import WindingHops
/-!
# Reordering spin and color on a winding cylinder
This is pointwise in the link field and includes the original time seam.
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Five.Exterior Five.Exterior.Slab InfiniteBox

open Finset

namespace Winding
open MeasureTheory Matrix Torus.Bridge Torus.Vacuum.Forest.Coupling
open scoped ComplexConjugate
variable {S : Type} [Fintype S] [DecidableEq S] {d : Board.Steps S}
  {q n : ℕ} (w : Board.Drift d q) (m : ℤ)

open Torus.Bridge.Plane (body spin spinor blocks diagonal_center diagonal_corner)

def slot (a : Path S n) (i : Torus.Spin) : Lattice.State (Points S n) :=
  ((a.1.2,a.2),a.1.1,i)

def pack (S : Type) (n : ℕ) : Path S n ⊕ Path S n ≃ Lattice.State (Points S n) where
  toFun a := slot (body a) (spin a)
  invFun p :=
    let a := ((p.2.1,p.1.1),p.1.2)
    if p.2.2 = 0 then Sum.inl a else Sum.inr a
  left_inv := by
    rintro (⟨⟨c,x⟩,t⟩|⟨⟨c,x⟩,t⟩) <;> simp [slot,body,Plane.spin]
  right_inv := by
    rintro ⟨⟨x,t⟩,c,i⟩
    fin_cases i <;> simp [slot,body,Plane.spin]

omit [Fintype S] in
lemma regroup (U : Field S n) :
    (Lattice.dirac (grid w m n) signs U).submatrix (pack S n) (pack S n) =
    spinor (hop w m U) := by
  ext a b
  simp only [Lattice.dirac,submatrix_apply,of_apply,Equiv.apply_eq_iff_eq,spinor]
  rfl

theorem identifies (U : Field S n) :
    (Lattice.dirac (grid w m n) signs U).submatrix (pack S n) (pack S n) =
    Board.timeDirac w m (ribbon U) := by
  have x : hop w m U 0 = blockDiagonal (fun t => Board.hop d ((ribbon U).1 t) 0) :=
    along w m U 0
  have y : hop w m U 1 = blockDiagonal (fun t => Board.hop d ((ribbon U).1 t) 1) :=
    along w m U 1
  rw [regroup,blocks,x,y,diagonal_center,diagonal_corner,backward,across]
  rfl

theorem determinant (U : Field S n) :
    (Lattice.dirac (grid w m n) signs U).det = (Board.timeDirac w m (ribbon U)).det := by
  rw [← det_submatrix_equiv_self (pack S n),identifies]

end Winding

#print axioms Winding.regroup
#print axioms Winding.identifies
#print axioms Winding.determinant

end FiveBox
end YMCS.Marked.FiniteLevel
