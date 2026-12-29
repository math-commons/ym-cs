import RepeatCover
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace Repeated
variable {ε : ℝ} {U : Field M} {V : Field N} {x : Site M} {y : Site N} {m : ℕ}
/-- A rectangular cover. The projection uses residues independently on
each axis, and there is no parity condition on the sheet numbers. -/
def Rect (M N : Shape) := ∀ i, (M i).val ∣ (N i).val

namespace Rect
variable (a : Rect M N)

def project : Site N →+ Site M where
  toFun y i := ZMod.castHom (a i) _ (y i)
  map_zero' := by funext i; exact map_zero _
  map_add' := by intro x y; funext i; exact map_add _ _ _

lemma moves (y : Site N) (z : Offset) :
    a.project (atOffset y z) = atOffset (a.project y) z := by
  funext i
  change ZMod.castHom (a i) _ (y i + (z i : ZMod (N i).val)) = _
  rw [map_add,map_intCast]
  rfl

def basepoint (N : Shape) (x : Site M) : Site N := fun i => (x i).val

lemma back (x : Site M) : a.project (basepoint N x) = x := by
  funext i
  change ZMod.castHom (a i) _ ((x i).val : ZMod (N i).val) = _
  rw [map_natCast,ZMod.natCast_zmod_val]

abbrev Sheets := ↥(a.project.ker)

def split : Site N ≃ Site M × a.Sheets where
  toFun y := (a.project y,⟨y - basepoint N (a.project y),by
    rw [AddMonoidHom.mem_ker,map_sub,back,sub_self]⟩)
  invFun z := z.2.val + basepoint N z.1
  left_inv y := sub_add_cancel _ _
  right_inv := by
    rintro ⟨x,⟨y,hy⟩⟩
    change a.project y = 0 at hy
    apply Prod.ext
    · change a.project (y + basepoint N x) = x
      rw [map_add,hy,back,zero_add]
    · apply Subtype.ext
      change y + basepoint N x - basepoint N (a.project (y + basepoint N x)) = y
      rw [map_add,hy,back,zero_add,add_sub_cancel_right]

def degree : ℕ := Fintype.card a.Sheets

lemma degree_pos : 0 < a.degree := Fintype.card_pos

lemma size : count N = count M * (a.degree:ℝ) := by
  have t := Fintype.card_congr a.split
  rw [Fintype.card_prod] at t
  unfold count degree
  exact_mod_cast t

lemma real_pos : (0:ℝ) < a.degree := Nat.cast_pos.mpr a.degree_pos

include a in
lemma grows (i : Axis) : (M i).val ≤ (N i).val := Nat.le_of_dvd (N i).pos (a i)

include a in
lemma finer (l : ℕ+) : Rect (fine l M) (fine l N) :=
  fun i => Nat.mul_dvd_mul_left _ (a i)

end Rect

end Repeated

end
end YMCS.Torus.Vacuum.Forest
