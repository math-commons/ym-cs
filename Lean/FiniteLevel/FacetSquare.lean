import MirrorMoments
/-!
# Four-link support of complex plaquette probes under every site reflection
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

namespace Facet

def side (U V : Field N) (x : Site N) (i j : Axis) :=
  U (x,i) = V (x,i) ∧ U (Torus.step x j,i) = V (Torus.step x j,i)

def agree (e : Place N) (U V : Field N) :=
  side U V e.1 (e.2+1) (e.2+2) ∧ side U V e.1 (e.2+2) (e.2+1)

lemma agree_mark {U V : Field N} {e : Place N} (a : agree e U V) :
    mark true e U = mark true e V := by
  simp only [mark,↓reduceIte,face,a.1.1,a.1.2,a.2.1,a.2.2]

variable (c : Cut N)

lemma support {w : Bool} {e : Place N} {U V : Field N}
    (r : c.zone w true e) (a : ∀ i x, c.region w (c.long i) x → U (x,i) = V (x,i)) :
    agree e U V := by
  obtain ⟨x,i⟩ := e
  have d : ∀ i j : Axis, i+1 ≠ i+2 ∧
      (i ≠ j ↔ i+1 = j ∨ i+2 = j) := by decide
  change c.region w (decide (i ≠ c.axis)) x at r
  simp only [(d i c.axis).2] at r
  obtain ⟨u,v⟩ := c.region_pair (d i c.axis).1 r
  rw [decide_eq_decide.mpr or_comm] at r
  obtain ⟨y,z⟩ := c.region_pair (d i c.axis).1.symm r
  exact ⟨⟨a _ _ u,a _ _ v⟩,a _ _ y,a _ _ z⟩

lemma reflect_side {U V : Field N} {x : Site N} {i j : Axis} (p : i ≠ j)
    (a : side U V (c.foot (decide (i=c.axis ∨ j=c.axis)) x) i j) :
    side (c.mirror U) (c.mirror V) x i j := by
  by_cases t : i = c.axis
  · subst i
    simp only [side,Cut.foot,true_or,decide_true,↓reduceIte] at a
    simp only [side,c.normal,show Torus.step (Torus.step x j) c.axis =
      Torus.step (Torus.step x c.axis) j from add_right_comm _ _ _,
      c.image_step _ p.symm,a.1,a.2,and_self]
  by_cases u : j = c.axis
  · subst j
    simp only [side,Cut.foot,or_true,decide_true,↓reduceIte,c.image_back] at a
    simpa only [side,c.parallel _ _ t] using a.symm
  simpa only [side,Cut.foot,t,u,or_self,decide_false,Bool.false_eq_true,↓reduceIte,c.parallel _ _ t,c.image_step _ u]
    using a

lemma reflect_agree {e : Place N} {U V : Field N}
    (a : agree (c.reflectMark true e) U V) : agree e (c.mirror U) (c.mirror V) := by
  have d : ∀ i j : Axis, i+1 ≠ i+2 ∧
      (i ≠ j ↔ i+1 = j ∨ i+2 = j) := by decide
  simp only [agree,Cut.reflectMark,spans,↓reduceIte,(d e.2 c.axis).2] at a
  refine ⟨reflect_side c (d e.2 c.axis).1 a.1,reflect_side c (d e.2 c.axis).1.symm ?_⟩
  rw [decide_eq_decide.mpr or_comm]
  exact a.2

lemma choose_wall (d : EvenBox N) (e : Place N) : ∃ c : Cut N, c.zone true true e := by
  obtain ⟨x,i⟩ := e
  obtain ⟨n,p⟩ := d i
  let c : Cut N := ⟨i,x i,n,p⟩
  refine ⟨c,?_⟩
  change c.wall (decide (i ≠ i)) x
  exact ⟨decide_eq_false (not_not.mpr rfl),Or.inl (by simp [Cut.height,Cut.coord,c])⟩

#print axioms agree_mark
#print axioms support
#print axioms reflect_side
#print axioms reflect_agree
#print axioms choose_wall
end Facet
end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
