import WindingGrid
/-!
# Entries of all three covariant shifts on the winding grid
The temporal matrix includes both the inverse site permutation and
the fermionic minus sign on the closing bond.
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

abbrev Path (S : Type) (n : ℕ) := Board.Row S × Fin (n+1)

def hop (U : Field S n) (i : Axis) : WilsonSlice.Mat (Path S n) :=
  Matrix.of fun a b => Lattice.shift (grid w m n) signs U i
    (a.1.2,a.2) (b.1.2,b.2) a.1.1 b.1.1

omit [Fintype S] in
lemma along (U : Field S n) (i : Fin 2) :
    hop w m U i.castSucc = blockDiagonal (fun t => Board.hop d ((ribbon U).1 t) i) := by
  have h : i.castSucc ≠ (2:Axis) := Fin.castSucc_ne_last i
  ext ⟨⟨a,x⟩,t⟩ ⟨⟨b,y⟩,s⟩
  by_cases e : t = s <;>
    simp [hop,Lattice.shift,space,signs,h,blockDiagonal_apply,Board.hop,Torus.Bridge.move,ribbon,e]

lemma transport_entry (a : Board.Ribbon S n) (t : Fin (n+1)) (x y : S) (c b : Color) :
    Board.transporter w m a t (c,x) (b,y) =
    if (Board.boundary w m t).symm x = y then (a.2 t x).val c b else 0 := by
  rw [Board.transporter,Board.perm_star,Board.perm_right]
  have h : x = Board.boundary w m t y ↔ (Board.boundary w m t).symm x = y :=
    (Board.boundary w m t).symm_apply_eq.symm
  change colour (a.2 t) (c,x) (b,Board.boundary w m t y) = _
  simp [colour,blockDiagonal_apply,h]

lemma time_entry {I : Type} [Fintype I] [DecidableEq I]
    (V : Fin (n+1) → WilsonSlice.Mat I) (x y : I) (t s : Fin (n+1)) :
    (blockDiagonal V * (TimeCycle.shift I ℂ n)ᵀ) (x,t) (y,s) =
      if finRotate _ t = s then (if t = Fin.last n then -1 else 1) * V t x y else 0 := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,blockDiagonal_apply,ite_mul,
    zero_mul,sum_ite_eq,mem_univ,if_true,transpose_apply,Seam.seam_entry,Seam.move,
    Equiv.prodCongr_apply]
  by_cases h : t+1 = s
  · subst s
    simp [mul_comm]
  simp [h,Ne.symm h]

lemma across (U : Field S n) :
    hop w m U 2 = blockDiagonal (Board.transporter w m (ribbon U)) *
      (TimeCycle.shift (Board.Row S) ℂ n)ᵀ := by
  ext ⟨⟨c,x⟩,t⟩ ⟨⟨b,y⟩,s⟩
  rw [time_entry,transport_entry]
  simp only [hop,of_apply,Lattice.shift,time,signs,true_and,Prod.mk.injEq,ribbon]
  split_ifs <;> first | rfl | simp_all

lemma backward (U : Field S n) :
    (hop w m U 2)ᴴ = TimeCycle.shift (Board.Row S) ℂ n *
      (blockDiagonal (Board.transporter w m (ribbon U)))ᴴ := by
  rw [across,conjTranspose_mul]
  congr 1
  ext i j
  simp [Seam.seam_entry,apply_ite star]

end Winding

#print axioms Winding.along
#print axioms Winding.transport_entry
#print axioms Winding.time_entry
#print axioms Winding.across
#print axioms Winding.backward

end FiveBox
end YMCS.Marked.FiniteLevel
