import LinkLabels
/-!
# Reflection and erasure for labeled oriented links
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

def flipLabels (l : Labels N) : Labels N :=
  fun e => alter (c.long e.2) (l (c.reflectMark false e))

def duplicate (l : Labels N) : Labels N := fun e =>
  if c.zone true false e then none else
    if c.zone false false e then l e else c.flipLabels l e

lemma flip_twice (l : Labels N) : c.flipLabels (c.flipLabels l) = l := by
  funext e
  have a : (c.reflectMark false e).2 = e.2 := rfl
  rw [flipLabels,flipLabels,reflectMark_twice,a,alter_twice]

lemma dup_wall (l : Labels N) {e : Place N} (h : c.zone true false e) :
    c.duplicate l e = none := if_pos h

lemma dup_inner (l : Labels N) {e : Place N} (h : c.inner false e) :
    c.duplicate l e = l e := by rw [duplicate,if_neg h.2,if_pos h.1]

lemma dup_back (l : Labels N) {e : Place N} (h : c.inner false e) :
    c.flipLabels (c.duplicate l) e = l e := by
  have a : ¬c.zone true false (c.reflectMark false e) := fun b =>
    h.2 ((c.wall_reflected _ _).mp b)
  have b : ¬c.zone false false (c.reflectMark false e) := fun v =>
    h.2 ((c.together _ _).mpr ⟨h.1,v⟩)
  conv_rhs => rw [← c.flip_twice l]
  rw [flipLabels,duplicate,if_neg a,if_neg b]
  rfl

lemma flip_occupied (l : Labels N) :
    occupied (c.flipLabels l) = occupied l ∘ c.reflectMark false := by
  funext e
  exact alter_occ _ _

lemma dup_occupied (l : Labels N) :
    occupied (c.duplicate l) = c.copy false true (occupied l) := by
  funext e
  by_cases h : c.zone true false e
  · simp [occupied,duplicate,h,copy]
  by_cases a : c.zone false false e <;>
    simp [occupied,duplicate,h,copy,fold,a,flipLabels,alter_occ]

lemma dup_count {l : Labels N} {e : Place N} (r : occupied l e = true)
    (h : c.zone true false e) : count (occupied (c.duplicate l)) +
      count (occupied (c.duplicate (c.flipLabels l))) < 2 * count (occupied l) := by
  rw [dup_occupied,dup_occupied,flip_occupied]
  exact c.drop_count r h

end Cut

end SiteCut

#print axioms SiteCut.Cut.flip_twice
#print axioms SiteCut.Cut.dup_wall
#print axioms SiteCut.Cut.dup_inner
#print axioms SiteCut.Cut.dup_back
#print axioms SiteCut.Cut.flip_occupied
#print axioms SiteCut.Cut.dup_occupied
#print axioms SiteCut.Cut.dup_count

end FiveBox
end YMCS.Marked.FiniteLevel
