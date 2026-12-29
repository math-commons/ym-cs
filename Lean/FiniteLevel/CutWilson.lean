import CutEntries
/-!
# Pointwise closed-cut Gram expansion of every integer-level Wilson determinant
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

lemma joined (B : Field N) :
    Glued c.n (fun U V => rowAt (c.present (c.paste B U V)))
      (fun U V => bondAt (c.present (c.paste B U V)))
      (rowAt (c.present B) 0) (rowAt (c.present B) c.width) := by
  have pc : Continuous fun U => c.paste B U U :=
    c.paste_cont continuous_const continuous_id continuous_id
  constructor
  · intro U V
    funext e
    have a : (↑(endIndex c.n + 1) : ZMod (c.shape 2).val) = 0 := by
      rw [← c.length,ZMod.natCast_self]
    change c.present _ (Bridge.Plane.join e.1 (↑(endIndex c.n + 1) : ZMod (c.shape 2).val),
      e.2.castSucc) = _
    rw [a,rowAt,Nat.cast_zero]
    rfl
  · exact fun U V => c.boundary_row B U V (Or.inl rfl)
  · exact fun U V => c.boundary_row B U V (Or.inr rfl)
  · exact fun U V _ h => c.near_row B U V h
  · exact fun U V _ h => c.near_bond B U V h
  · intro U V i h
    rw [← c.paste_swap B V U,c.reflect_row _ (j:=c.n+2-i)
      (by rw [period_width]; unfold width; omega)]
    exact c.near_row _ _ _ (Nat.sub_le _ _)
  · intro U V i h
    rw [← c.paste_swap B V U,c.reflect_bond _ (j:=c.n+1-i)
      (by rw [period_width]; unfold width; omega)]
    rw [c.near_bond _ _ _ (show c.n+1-i < c.width by unfold width; omega)]
  · intro i
    apply continuous_pi
    rintro ⟨x,j⟩
    simp_rw [row_read]
    exact continuous_pi_iff.mp pc (c.point x i,c.perm j.castSucc)
  · intro i
    apply continuous_pi
    intro x
    simp_rw [bond_read]
    exact continuous_pi_iff.mp pc (c.point x i,c.axis)

theorem expansion (B : Field N) (k : ℤ) :
    Expansion (fun V U => determinant k (c.paste B U V)) := by
  obtain ⟨t,p⟩ := Rigid.density_reindex c.origin c.perm 0 k
  have e (U : Field N) : determinant t (c.present U) = determinant k U := by
    simpa [density,Torus.gauge,present] using p U
  have z := signed_expand (U:=fun U V => c.present (c.paste B U V)) c.length t (c.joined B)
  simp_rw [e] at z
  exact z

end Cut

end SiteCut

#print axioms SiteCut.Cut.joined
#print axioms SiteCut.Cut.expansion

end FiveBox
end YMCS.Marked.FiniteLevel
