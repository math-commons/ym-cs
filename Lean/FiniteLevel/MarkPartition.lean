import MarkSides
/-!
# Product decomposition over interior, reflected interior and common wall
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

def inner (p : Bool) (e : Place N) := c.zone false p e ∧ ¬ c.zone true p e

lemma fixed {p : Bool} {e : Place N} (h : c.zone true p e) :
    c.reflectMark p e = e := Prod.ext (c.fixed_foot h) rfl

lemma together (p : Bool) (e : Place N) :
    c.zone true p e ↔ c.zone false p e ∧ c.zone false p (c.reflectMark p e) :=
  c.wall_iff _ _

lemma outer (p : Bool) (e : Place N) :
    c.inner p (c.reflectMark p e) ↔ ¬ c.zone false p e := by
  have h : c.zone false p e ∨ c.zone false p (c.reflectMark p e) := c.side_or _ _
  rw [inner,together,reflectMark_twice]
  tauto

def interior (p : Bool) (f : Place N → ℝ) :=
  ∏ e, if c.inner p e then f e else 1

def shared (p : Bool) (f : Place N → ℝ) :=
  ∏ e, if c.zone true p e then f e else 1

lemma split_prod (p : Bool) (f : Place N → ℝ) :
    ∏ e, f e = c.shared p f * (c.interior p f * c.interior p (f ∘ c.reflectMark p)) := by
  let r : Equiv.Perm (Place N) := ⟨_,_,c.reflectMark_twice p,c.reflectMark_twice p⟩
  unfold shared interior
  conv_rhs =>
    rhs; rhs
    rw [← Equiv.prod_comp r]
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun e _ => ?_
  dsimp only [r,Equiv.coe_fn_mk,Function.comp_apply]
  simp only [outer,reflectMark_twice]
  simp only [inner,together]
  by_cases a : c.zone false p e <;> by_cases b : c.zone false p (c.reflectMark p e) <;> simp [a,b]

lemma on_wall (p : Bool) (B U V : Field N) {e : Place N} (h : c.zone true p e) :
    mark p e (c.paste B U V) = mark p e B :=
  c.local_mark h fun i x t => c.paste_wall B U V (x,i) t

lemma on_side (p : Bool) (B U V : Field N) {e : Place N} (h : c.inner p e) :
    mark p e (c.paste B U V) = mark p e (c.paste B U U) :=
  c.local_mark h.1 fun i x t => c.paste_near B U V U (x,i) t

end Cut

end SiteCut

#print axioms SiteCut.Cut.fixed
#print axioms SiteCut.Cut.together
#print axioms SiteCut.Cut.outer
#print axioms SiteCut.Cut.split_prod
#print axioms SiteCut.Cut.on_wall
#print axioms SiteCut.Cut.on_side

end FiveBox
end YMCS.Marked.FiniteLevel
