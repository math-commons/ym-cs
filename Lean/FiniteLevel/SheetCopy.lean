import RowSpread
/-!
# Copying an entire sheet by one-dimensional folding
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

open Row
def layer (i d : Axis) (s : Pattern N) (x : ZMod (N d).val) (y : Site N) :=
  s (Function.update y d x,i)

def ClosedCopies (Q : Pattern N → Prop) :=
  ∀ c : Cut N, ∀ s, Q s → Q (c.copy true false s)

lemma Cut.scalar_foot (c : Cut N) (b : Bool) (x : Site N) :
    c.foot b x = Function.update x c.axis (c.base+c.base-x c.axis-b.toNat) := by
  cases b
  · simp [Cut.foot,Cut.image]
  · funext i
    by_cases h : i = c.axis
    · subst i
      simp [Cut.foot,Cut.image,Torus.step]
      abel
    · simp [Cut.foot,Cut.image,Torus.step,h]

lemma Cut.scalar_copy (c : Cut N) (i : Axis) (s : Pattern N)
    (x : ZMod (N c.axis).val) :
    layer i c.axis (c.copy true false s) x =
      layer i c.axis s (phi c.width (decide (i ≠ c.axis)) c.base x) := by
  funext y
  simp only [layer,Cut.copy,Bool.false_eq_true,false_and,↓reduceIte,Cut.fold,
    Cut.zone,Cut.region,Cut.inside,Cut.height,Cut.coord,Function.update_self,
    spans,Cut.reflectMark,c.scalar_foot,Function.update_idem,phi]
  split <;> rfl

lemma layer_copy {Q : Pattern N → Prop} (g : ClosedCopies Q) (i d : Axis)
    {n : ℕ} (p : (N d).val = endIndex n + 1) {s : Pattern N} (r : Q s)
    (z : ZMod (N d).val) : ∃ t, Q t ∧ ∀ x,
      layer i d t x = layer i d s (phi (n+2) (decide (i ≠ d)) z x) := by
  let c : Cut N := ⟨d,z,n,p⟩
  exact ⟨_, g c s r, c.scalar_copy i s⟩

lemma spread_side {Q : Pattern N → Prop} (l : EvenBox N) (g : ClosedCopies Q)
    {i d : Axis} (b : i ≠ d) (P : (Site N → Bool) → Prop) {s : Pattern N} (r : Q s)
    {x : ZMod (N d).val} (u : P (layer i d s x)) :
    ∃ t, Q t ∧ ∀ z, P (layer i d t z) := by
  obtain ⟨n,p⟩ := l d
  have w : (N d).val = n+2+(n+2) := by unfold endIndex at p; omega
  refine Row.spread (P:=fun t z => P (layer i d t z)) w ?_ r u
  intro a v z
  obtain ⟨t,j,e⟩ := layer_copy g i d p v z
  refine ⟨t,j,fun y h => ?_⟩
  rw [e,decide_eq_true b]
  exact h

end SiteCut

#print axioms SiteCut.Cut.scalar_foot
#print axioms SiteCut.Cut.scalar_copy
#print axioms SiteCut.layer_copy
#print axioms SiteCut.spread_side

end FiveBox
end YMCS.Marked.FiniteLevel
