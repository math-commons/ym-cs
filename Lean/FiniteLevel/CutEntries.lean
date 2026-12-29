import CutOrbit
/-!
# Read the forward and reflected histories directly from the original links
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace Cut
variable (c : Cut N)

open Bridge.Plane (Base)

lemma row_read (U : Field N) (i : ℕ) (x : Base c.shape) (j : Fin 2) :
    rowAt (c.present U) i (x,j) = U (c.point x i,c.perm j.castSucc) := rfl

lemma bond_read (U : Field N) (i : ℕ) (x : Base c.shape) :
    bondAt (c.present U) i x = U (c.point x i,c.axis) := by
  change U (c.point x i,c.perm 2) = _
  rw [turn]

lemma orient (j : Fin 2) : c.perm j.castSucc ≠ c.axis :=
  fun e => Fin.castSucc_ne_last j (c.perm.injective (e.trans c.turn.symm))

lemma reflect_row (U : Field N) {i j : ℕ} (h : i+j = (N c.axis).val) :
    rowAt (c.present (c.mirror U)) i = rowAt (c.present U) j := by
  funext ⟨x,a⟩
  rw [row_read,row_read,parallel _ _ _ (c.orient a),point_back _ _ h]

lemma reflect_bond (U : Field N) {i j : ℕ} (h : i+1+j = (N c.axis).val) :
    bondAt (c.present (c.mirror U)) i = (bondAt (c.present U) j)⁻¹ := by
  funext x
  rw [Pi.inv_apply,bond_read,bond_read,normal,point_step,point_back _ _ h]

lemma boundary_row (B U V : Field N) {i : ℕ} (h : i = 0 ∨ i = c.width) :
    rowAt (c.present (c.paste B U V)) i = rowAt (c.present B) i := by
  funext ⟨x,j⟩
  rw [row_read,row_read]
  apply paste_wall
  simp only [wall,long,c.orient j,decide_false,point_height _ _
    (show i < (N c.axis).val by have := c.two; rw [period_width]; omega),true_and]
  exact h

lemma near_row (B U V : Field N) {i : ℕ} (h : i ≤ c.width) :
    rowAt (c.present (c.paste B U V)) i = rowAt (c.present (c.paste B U U)) i := by
  funext ⟨x,j⟩
  rw [row_read,row_read]
  apply paste_near
  simp [inside,long,c.orient j,point_height _ _
    (show i < (N c.axis).val by have := c.two; rw [period_width]; omega),h]

lemma near_bond (B U V : Field N) {i : ℕ} (h : i < c.width) :
    bondAt (c.present (c.paste B U V)) i = bondAt (c.present (c.paste B U U)) i := by
  funext x
  rw [bond_read,bond_read]
  apply paste_near
  simp [inside,long,point_height _ _
    (show i < (N c.axis).val by rw [period_width]; omega),h]

end Cut

end SiteCut

#print axioms SiteCut.Cut.row_read
#print axioms SiteCut.Cut.bond_read
#print axioms SiteCut.Cut.orient
#print axioms SiteCut.Cut.reflect_row
#print axioms SiteCut.Cut.reflect_bond
#print axioms SiteCut.Cut.boundary_row
#print axioms SiteCut.Cut.near_row
#print axioms SiteCut.Cut.near_bond

end FiveBox
end YMCS.Marked.FiniteLevel
