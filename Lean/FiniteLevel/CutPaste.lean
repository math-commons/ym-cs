import CutMirror
/-!
# Paste two independent closed halves sharing the spatial boundary links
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

def paste (B U V : Field N) : Field N := fun e =>
  if c.wall (c.long e.2) e.1 then B e else
  if c.inside (c.long e.2) e.1 then U e else c.mirror V e

lemma paste_wall (B U V : Field N) (e : Place N) (h : c.wall (c.long e.2) e.1) :
    c.paste B U V e = B e := if_pos h

lemma paste_near (B U V W : Field N) (e : Place N) (h : c.inside (c.long e.2) e.1) :
    c.paste B U V e = c.paste B U W e := by simp only [paste,if_pos h]

lemma wall_reflected (b : Bool) (x : Site N) : c.wall b (c.foot b x) ↔ c.wall b x := by
  rw [wall_iff,wall_iff,foot_foot,and_comm]

lemma paste_swap (B U V : Field N) : c.mirror (c.paste B U V) = c.paste B V U := by
  funext e
  have a : (c.edge e).2 = e.2 := rfl
  by_cases b : c.wall (c.long e.2) e.1
  · have m : c.edge e = e := Prod.ext (c.fixed_foot b) rfl
    simp only [mirror,b.1,Bool.false_eq_true,if_false,m]
    rw [c.paste_wall _ _ _ _ b,c.paste_wall _ _ _ _ b]
  have d : ¬ c.wall (c.long (c.edge e).2) (c.edge e).1 :=
    fun h => b ((c.wall_reflected _ _).mp h)
  by_cases t : c.inside (c.long e.2) e.1
  · have u : ¬ c.inside (c.long (c.edge e).2) (c.edge e).1 :=
      fun h => b ((c.wall_iff _ _).mpr ⟨t,h⟩)
    have p : c.paste B U V (c.edge e) = c.mirror V (c.edge e) := by
      rw [paste,if_neg d,if_neg u]
    rw [paste,if_neg b,if_pos t]
    change c.mirror _ e = V e
    unfold mirror at p ⊢
    simp only [p,a,edge_edge]
    split <;> simp
  · have u : c.inside (c.long (c.edge e).2) (c.edge e).1 :=
      (c.side_or _ _).resolve_left t
    have p : c.paste B U V (c.edge e) = U (c.edge e) := by
      rw [paste,if_neg d,if_pos u]
    conv_rhs => rw [paste,if_neg b,if_neg t]
    rw [mirror,mirror,p]

lemma paste_cont {Y : Type} [TopologicalSpace Y] {B U V : Y → Field N}
    (b : Continuous B) (u : Continuous U) (v : Continuous V) :
    Continuous (fun y => c.paste (B y) (U y) (V y)) := by
  apply continuous_pi
  intro e
  dsimp only [paste]
  split_ifs
  · exact (continuous_apply e).comp b
  · exact (continuous_apply e).comp u
  · exact (continuous_apply e).comp (c.mirror_cont.comp v)

end Cut

end SiteCut

#print axioms SiteCut.Cut.paste_wall
#print axioms SiteCut.Cut.paste_near
#print axioms SiteCut.Cut.wall_reflected
#print axioms SiteCut.Cut.paste_swap
#print axioms SiteCut.Cut.paste_cont

end FiveBox
end YMCS.Marked.FiniteLevel
