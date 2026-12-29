import GaugeEdge
import GaugeNeighbour
import ForwardWords
set_option autoImplicit false
open Finset Filter Matrix
open scoped Topology Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.GaugeCover
noncomputable section
open Vacuum Vacuum.Forest Vacuum.Slice Vacuum.Slice.Continuation
variable {M : Shape} {k h n : ℕ} {I J : Type} {s t u r δ ε : ℝ}
open Cells LatticePaths Prediction
variable (P : Grid M h) (U : Field M) {a b : Box}

def route (a : Box) : List Dir := ordered a 0

lemma route_len (a : Box) : (route a).length = a 0 + a 1 + a 2 := by
  simp [route,ordered,axisWord,add_assoc]

lemma route_count (a : Box) (j : Axis) (b : Bool) :
    (route a).count (j,b) = if b then 0 else a j := by
  fin_cases j <;> cases b <;> simp [route,ordered,axisWord,List.count_replicate]

lemma route_add (a b : Box) : (route (a+b)).Perm (route a ++ route b) := by
  rw [List.perm_iff_count]
  rintro ⟨j,t⟩
  cases t <;> simp [route_count]

lemma route_end (x : Site M) (a : Box) :
    (links U).endAt x (route a) = x + place M a := by
  change x + TreeQuotient.offset (d M) (ordered a 0) = _
  rw [ordered_offset]
  funext i
  simp only [Pi.add_apply,place,Finset.sum_apply,Pi.zero_apply,zero_smul,sub_zero,Pi.smul_apply,d]
  rw [sum_eq_single i]
  · rw [Pi.single_eq_same,nsmul_eq_mul,mul_one]
  · intro j _ ne
    rw [Pi.single_eq_of_ne (Ne.symm ne),smul_zero]
  · simp

lemma Grid.cost (u : k < 4) (x : Site M) :
    ((route (P.delta k x)).length:ℝ) ≤ 66*h := by
  rw [route_len]
  exact_mod_cast (show P.delta k x 0 + P.delta k x 1 + P.delta k x 2 ≤ 66*h by
    have := P.range u x 0
    have := P.range u x 1
    have := P.range u x 2
    omega)

def carry (U : Field M) (o a : Box) := (links U).along (place M o) (route a)
def Grid.ref (P : Grid M h) (U : Field M) (k : ℕ) (x : Site M) :=
  carry U (P.origin k x) (P.delta k x)

end
end YMCS.Torus.GaugeCover
