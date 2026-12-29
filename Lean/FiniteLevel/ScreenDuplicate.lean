import ScreenSplit
/-!
# Doubling either open half gives a new list of parallel transverse insertions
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
open Layer

def both (P : List (Layer N c.axis)) := P ++ P.map c.reversed

lemma length_both (P : List (Layer N c.axis)) : (c.both P).length = 2 * P.length := by
  simp [both,two_mul]

lemma eval_reverse (P : List (Layer N c.axis)) (U : Field N) :
    Layer.eval (P.map c.reversed) U = conj (Layer.eval P (c.mirror U)) := by
  induction P with
  | nil => simp
  | cons F L ih => simp only [List.map_cons,Layer.cons,ih,reversed,map_mul]

lemma interior_eval {P : List (Layer N c.axis)} (p : c.interiorLayers P) (B U V : Field N) :
    Layer.eval P (c.paste B U V) = Layer.eval P U := by
  induction P with
  | nil => rfl
  | cons F L ih =>
    obtain ⟨h,t⟩ := p F List.mem_cons_self
    have l : c.interiorLayers L := fun G g => p G (List.mem_cons_of_mem _ g)
    rw [Layer.cons,c.onLeft F B U V h t,ih l,Layer.cons]

theorem both_eval {P : List (Layer N c.axis)} (p : c.interiorLayers P) (B U V : Field N) :
    Layer.eval (c.both P) (c.paste B U V) = Layer.eval P U * conj (Layer.eval P V) := by
  rw [both,Layer.append,c.eval_reverse,c.paste_swap,c.interior_eval p,c.interior_eval p]

#print axioms length_both
#print axioms eval_reverse
#print axioms interior_eval
#print axioms both_eval
end Cut

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
