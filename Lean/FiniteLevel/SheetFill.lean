import SheetCopy
/-!
# Dissemination from one face to a full sheet and at least one of each adjacent pair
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

def fullLayer (i : Axis) (s : Pattern N) (x : ZMod (N i).val) :=
  ∀ y, layer i i s x y = true

lemma fill_layer {Q : Pattern N → Prop} (l : EvenBox N) (g : ClosedCopies Q)
    {i : Axis} {s : Pattern N} (r : Q s) {x : Site N} (u : s (x,i) = true) :
    ∃ t, Q t ∧ fullLayer i t (x i) := by
  obtain ⟨a,b,ha,hb,k,t⟩ : ∃ a b : Axis, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧
      ∀ j : Axis, j = a ∨ j = b ∨ j = i :=
    (by decide : ∀ i : Axis, ∃ a b : Axis, i ≠ a ∧ i ≠ b ∧ a ≠ b ∧
      ∀ j : Axis, j = a ∨ j = b ∨ j = i) i
  obtain ⟨s₁,r₁,v⟩ := spread_side l g ha (fun f => f x = true) r
    (x:=x a) (by simpa [layer])
  have y (j : ZMod (N a).val) : layer i b s₁ (x b) (Function.update x a j) = true := by
    simpa only [layer,Function.update_comm k,Function.update_eq_self] using v j
  obtain ⟨s₂,r₂,w⟩ := spread_side l g hb
    (fun f => ∀ j, f (Function.update x a j) = true) r₁ y
  refine ⟨s₂,r₂,fun z => ?_⟩
  have h : Function.update z i (x i) =
      Function.update (Function.update x a (z a)) b (z b) := by
    funext j
    rcases t j with e | e | e <;> subst j <;> simp [k,ha,hb,ha.symm,hb.symm]
  rw [layer,h]
  exact w (z b) (z a)

lemma fill_pair {Q : Pattern N → Prop} (l : EvenBox N) (g : ClosedCopies Q)
    {i : Axis} {s : Pattern N} (r : Q s) {x : ZMod (N i).val} (u : fullLayer i s x) :
    ∃ t, Q t ∧ ∀ z, fullLayer i t z ∨ fullLayer i t (z+1) := by
  obtain ⟨n,p⟩ := l i
  have w : (N i).val = n+2+(n+2) := by unfold endIndex at p; omega
  refine Row.spread (P:=fun t z => fullLayer i t z ∨ fullLayer i t (z+1)) w ?_
    r (x:=x) (Or.inl u)
  intro a v z
  obtain ⟨t,j,e⟩ := layer_copy g i i p v z
  refine ⟨t,j,fun y h => ?_⟩
  simp only [fullLayer,e,ne_eq,not_true_eq_false,decide_false]
  rcases Row.pair w z y with ⟨b,c⟩ | ⟨b,c⟩
  · rw [b,c]; exact h
  · rw [b,c]; exact h.symm

end SiteCut

#print axioms SiteCut.fill_layer
#print axioms SiteCut.fill_pair

end FiveBox
end YMCS.Marked.FiniteLevel
