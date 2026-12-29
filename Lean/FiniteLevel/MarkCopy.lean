import MarkProduct
/-!
# Copy a half-pattern, optionally erasing marks on the wall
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

def fold (p : Bool) (e : Place N) :=
  if c.zone false p e then e else c.reflectMark p e

def copy (p drop : Bool) (s : Pattern N) : Pattern N := fun e =>
  if drop ∧ c.zone true p e then false else s (c.fold p e)

lemma fold_reflect (p : Bool) (e : Place N) :
    c.fold p (c.reflectMark p e) = c.fold p e := by
  unfold fold
  rw [reflectMark_twice]
  have h : c.zone false p e ∨ c.zone false p (c.reflectMark p e) := c.side_or _ _
  split_ifs with a b b
  · exact c.fixed ((c.together _ _).mpr ⟨b,a⟩)
  · rfl
  · rfl
  · tauto

lemma copy_reflect (p drop : Bool) (s : Pattern N) :
    c.copy p drop s ∘ c.reflectMark p = c.copy p drop s := by
  funext e
  have h : c.zone true p (c.reflectMark p e) ↔ c.zone true p e := c.wall_reflected _ _
  simp only [Function.comp_apply,copy,h,fold_reflect]

lemma copy_inner (drop : Bool) (s : Pattern N) {p : Bool} {e : Place N}
    (h : c.inner p e) : c.copy p drop s e = s e := by
  simp [copy,fold,h.1,h.2]

lemma copy_wall (drop : Bool) (s : Pattern N) {p : Bool} {e : Place N}
    (h : c.zone true p e) : c.copy p drop s e = if drop then false else s e := by
  have a := ((c.together _ _).mp h).1
  simp [copy,fold,h,a]

lemma b_flip (p : Bool) (a : ℝ → ℝ) (s : Pattern N) (B : Field N) :
    c.boundary p a (s ∘ c.reflectMark p) B = c.boundary p a s B := by
  unfold boundary shared
  refine prod_congr rfl fun e _ => ?_
  by_cases h : c.zone true p e
  · simp [atMark,c.fixed h]
  simp [h]

lemma b_copy (p d : Bool) (a : ℝ → ℝ) (s : Pattern N) (B : Field N) :
    c.boundary p a (c.copy p d s) B = if d then 1 else c.boundary p a s B := by
  unfold boundary shared
  cases d
  · refine prod_congr rfl fun e _ => ?_
    by_cases h : c.zone true p e
    · simp [atMark,h,c.copy_wall false s h]
    simp [h]
  · refine prod_eq_one fun e _ => ?_
    by_cases h : c.zone true p e
    · simp [atMark,h,c.copy_wall true s h]
    simp [h]

lemma half_copy (p d : Bool) (a : ℝ → ℝ) (s : Pattern N) (B U : Field N) :
    c.halfWeight p a (c.copy p d s) B U = c.halfWeight p a s B U := by
  unfold halfWeight interior
  refine prod_congr rfl fun e _ => ?_
  by_cases h : c.inner p e
  · simp [h,atMark,c.copy_inner d s h]
  simp [h]

end Cut

end SiteCut

#print axioms SiteCut.Cut.fold_reflect
#print axioms SiteCut.Cut.copy_reflect
#print axioms SiteCut.Cut.copy_inner
#print axioms SiteCut.Cut.copy_wall
#print axioms SiteCut.Cut.b_flip
#print axioms SiteCut.Cut.b_copy
#print axioms SiteCut.Cut.half_copy

end FiveBox
end YMCS.Marked.FiniteLevel
