import ScreenData
/-!
# What a transverse insertion sees on a sewn pair of half boxes
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Cut
variable (c : Cut N)
def reversed (F : Layer N c.axis) : Layer N c.axis where
  atSite := c.image F.atSite
  fn U := conj (F.fn (c.mirror U))
  cont := Complex.continuous_conj.comp (F.cont.comp c.mirror_cont)
  bound U := by rw [RCLike.norm_conj]; exact F.bound _
  depends U V h := by
    apply congrArg
    apply F.depends
    intro x j e t
    rw [c.parallel U _ t,c.parallel V _ t]
    exact h _ _ (by rw [c.image_same,c.image_same,e]) t

variable (F : Layer N c.axis) (B U V : Field N)

lemma height_same {x y : Site N} (h : x c.axis = y c.axis) : c.height x = c.height y := by
  simp only [height,coord,h]

lemma onWall (h : c.wall false F.atSite) : F.fn (c.paste B U V) = F.fn B := by
  apply F.depends
  intro x j s t
  apply c.paste_wall
  change c.wall (c.long j) x
  simpa only [wall,long,decide_eq_false t,c.height_same s] using h

lemma onLeft (h : ¬ c.wall false F.atSite) (u : c.inside false F.atSite) :
    F.fn (c.paste B U V) = F.fn U := by
  apply F.depends
  intro x j s t
  have a : c.long (x,j).2 = false := decide_eq_false t
  simp only [paste,a,show c.wall false (x,j).1 ↔ c.wall false F.atSite by
    simp only [wall,c.height_same s],if_neg h]
  exact if_pos (show c.inside false x by simp only [inside,c.height_same s]; exact u)

lemma onRight (u : ¬ c.inside false F.atSite) :
    F.fn (c.paste B U V) = conj ((c.reversed F).fn V) := by
  simp only [reversed,starRingEnd_apply,star_star]
  apply F.depends
  intro x j s t
  have a : c.long (x,j).2 = false := decide_eq_false t
  have r : ¬ c.inside false x := by simp only [inside,c.height_same s]; exact u
  simp only [paste,a,if_neg r,if_neg (show ¬ c.wall false x from
    fun b => r ((c.wall_iff _ _).mp b).1)]

#print axioms reversed
#print axioms onWall
#print axioms onLeft
#print axioms onRight
end Cut

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
