import MarkImage
/-!
# A marked plaquette in a closed half uses only links from that half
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

def region (w b : Bool) (x : Site N) := if w then c.wall b x else c.inside b x

lemma shrink {w b a : Bool} {x : Site N} (r : c.region w b x) (p : a.toNat ≤ b.toNat) :
    c.region w a x := by
  cases w
  · exact Nat.le_trans (Nat.add_le_add_left p _) (show c.inside b x from r)
  · change c.wall b x at r
    change c.wall a x
    rw [r.1] at p
    exact ⟨by cases a <;> simp_all only [Bool.toNat_true,Bool.toNat_false]; omega,r.2⟩

lemma lane {w : Bool} {x : Site N} {j : Axis} (h : j ≠ c.axis)
    {b : Bool} (r : c.region w b x) : c.region w b (Torus.step x j) := by
  simp only [region,wall,inside,c.height_side x h] at *
  exact r

lemma upper_lane {w : Bool} {x : Site N} (r : c.region w true x) :
    c.region w false (Torus.step x c.axis) := by
  cases w
  · change c.inside true x at r
    change c.inside false _
    rw [inside,c.height_up r]
    simpa [inside] using r
  · exact absurd (show c.wall true x from r).1 (by decide)

lemma region_pair {w : Bool} {x : Site N} {i j : Axis} (p : i ≠ j)
    (r : c.region w (decide (i = c.axis ∨ j = c.axis)) x) :
    c.region w (c.long i) x ∧ c.region w (c.long i) (Torus.step x j) := by
  have a : c.region w (c.long i) x := c.shrink r (by
    by_cases h : i = c.axis <;> simp [long,h])
  refine ⟨a,?_⟩
  by_cases h : j = c.axis
  · subst j
    simp only [long,p,decide_false] 
    simp only [or_true,decide_true] at r
    exact c.upper_lane r
  exact c.lane h a

def zone (w p : Bool) (e : Place N) := c.region w (spans p e.2 c.axis) e.1

lemma local_mark {w p : Bool} {e : Place N} {U V : Field N}
    (r : c.zone w p e) (a : ∀ i x, c.region w (c.long i) x → U (x,i) = V (x,i)) :
    mark p e U = mark p e V := by
  obtain ⟨x,i⟩ := e
  cases p
  · exact congrArg Vacuum.defect (a i x r)
  · have d : ∀ i j : Axis, i+1 ≠ i+2 ∧
        (i ≠ j ↔ i+1 = j ∨ i+2 = j) := by decide
    change c.region w (decide (i ≠ c.axis)) x at r
    simp only [(d i c.axis).2] at r
    obtain ⟨u,v⟩ := c.region_pair (d i c.axis).1 r
    simp only [show decide (i+1 = c.axis ∨ i+2 = c.axis) = decide (i+2 = c.axis ∨ i+1 = c.axis) from decide_eq_decide.mpr or_comm] at r
    obtain ⟨y,z⟩ := c.region_pair (d i c.axis).1.symm r
    simp only [mark,↓reduceIte,face,a _ _ u,a _ _ v,a _ _ y,a _ _ z]

end Cut

end SiteCut

#print axioms SiteCut.Cut.shrink
#print axioms SiteCut.Cut.lane
#print axioms SiteCut.Cut.upper_lane
#print axioms SiteCut.Cut.region_pair
#print axioms SiteCut.Cut.local_mark

end FiveBox
end YMCS.Marked.FiniteLevel
