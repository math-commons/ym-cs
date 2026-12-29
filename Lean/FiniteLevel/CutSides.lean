import CutGeometry
/-!
# Distinguish crossing bonds, fixed boundary variables and the two open halves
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

lemma foot_zero (x : Site N) (a : c.height x = 0) : c.height (c.foot false x) = 0 := by
  have z := (ZMod.val_eq_zero _).mp a
  simp [height,coord_foot,z]

lemma reflected_sum {b : Bool} {x : Site N} (a : 0 < c.height x + b.toNat) :
    c.height (c.foot b x) + c.height x + b.toNat = c.width + c.width := by
  have u : c.height x + b.toNat ≤ (N c.axis).val := by
    have w := c.bound x
    rw [c.period_width]
    cases b <;> simp <;> omega
  have e : c.coord (c.foot b x) =
      (((N c.axis).val - (c.height x + b.toNat) : ℕ) : ZMod (N c.axis).val) := by
    rw [coord_foot,Nat.cast_sub u,Nat.cast_add,ZMod.natCast_self,height,ZMod.natCast_zmod_val]
    abel
  have d := congrArg ZMod.val e
  rw [ZMod.val_natCast_of_lt (by omega)] at d
  change c.height (c.foot b x) = _ at d
  rw [← c.period_width]
  omega

def inside (b : Bool) (x : Site N) := c.height x + b.toNat ≤ c.width
def wall (b : Bool) (x : Site N) :=
  b = false ∧ (c.height x = 0 ∨ c.height x = c.width)

lemma side_or (b : Bool) (x : Site N) :
    c.inside b x ∨ c.inside b (c.foot b x) := by
  by_cases v : 0 < c.height x + b.toNat
  · have p := c.reflected_sum v
    unfold inside
    cases b <;> simp at * <;> omega
  · left
    unfold inside
    omega

lemma wall_iff (b : Bool) (x : Site N) :
    c.wall b x ↔ c.inside b x ∧ c.inside b (c.foot b x) := by
  unfold wall inside
  by_cases v : 0 < c.height x + b.toNat
  · have p := c.reflected_sum v
    cases b <;> simp at * <;> omega
  · cases b
    · have a : c.height x = 0 := by simp at v; omega
      simp [a,c.foot_zero x a]
    · simp at v

lemma fixed_foot {b : Bool} {x : Site N} (h : c.wall b x) : c.foot b x = x := by
  obtain ⟨rfl,u⟩ := h
  have t : c.height (c.foot false x) = c.height x := by
    rcases u with a | a
    · exact (c.foot_zero x a).trans a.symm
    have f := c.reflected_sum (b:=false) (x:=x) (by have := c.two; omega)
    simp at f
    omega
  have q : c.coord (c.foot false x) = c.coord x := ZMod.val_injective _ t
  funext i
  by_cases e : i = c.axis
  · subst i
    unfold coord at q
    exact sub_left_inj.mp q
  · exact c.image_ne x e

end Cut

end SiteCut

#print axioms SiteCut.Cut.foot_zero
#print axioms SiteCut.Cut.reflected_sum
#print axioms SiteCut.Cut.side_or
#print axioms SiteCut.Cut.wall_iff
#print axioms SiteCut.Cut.fixed_foot

end FiveBox
end YMCS.Marked.FiniteLevel
