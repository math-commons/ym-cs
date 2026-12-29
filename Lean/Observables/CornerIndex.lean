import CornerMirror

/-!
# Position the reflected word across the link cut with the one-tick offset
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Filter
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Corner.Clover
open Torus Torus.Bridge Torus.Rigid
open Chart Half Reversal
open InfiniteBox InfiniteBox.Discrete
variable {N : Shape} {d e o i j : Axis} {x : Chart.Index} {r s n m l : ℕ}
variable {P : Pattern m} {U V : Input} {f g : Input → ℂ}
variable {w : Mesh 1} {L : Axis → ℕ}

lemma reflected_coord (h : (N d).val = lengthOf r)
    (a : x d ≤ r) (b : i=d → x d < r) :
    ((atRow r 0 true d x i d:ℕ) : ZMod (N d).val) =
      -(x d:ZMod (N d).val) - 1 - if i=d then 1 else 0 := by
  let j : ℕ := if i=d then 1 else 0
  have p : atRow r 0 true d x i d + x d + 1 + j = (N d).val := by
    rw [h]
    simp only [atRow,if_true,mul_zero,zero_add,one_mul,j,lengthOf]
    split_ifs with t
    · have := b t
      omega
    omega
  have q := congrArg (Nat.cast : ℕ → ZMod (N d).val) p
  rw [Nat.cast_add,Nat.cast_add,Nat.cast_add,Nat.cast_one,ZMod.natCast_self] at q
  rw [show (if i=d then (1 : ZMod (N d).val) else 0) = (j:ZMod (N d).val)
    by simp only [j,apply_ite Nat.cast,Nat.cast_one,Nat.cast_zero]]
  apply eq_sub_iff_add_eq.mpr
  apply eq_sub_iff_add_eq.mpr
  apply eq_neg_iff_add_eq_zero.mpr
  rw [← q]
  abel

lemma indexed (h : (N d).val = lengthOf r)
    (a : x d ≤ r) (b : i=d → x d < r) :
    point N (atRow r 0 true d x i) =
      if i=d then mirrorSite d (point N x) - Pi.single d 1 else mirrorSite d (point N x) := by
  funext e
  by_cases v : e=d
  · subst e
    have u := reflected_coord h a b
    by_cases p : i=d <;> simp [point,pointwise,p] at u ⊢ <;> exact u
  by_cases p : i=d <;> simp [point,pointwise,p,atRow,v]

lemma input_view (h : (N d).val = lengthOf r) (A : Field N)
    (a : x d ≤ r) (b : i=d → x d < r) :
    view r 0 true d (input A) (x,i) = input (mirrorField d A) (x,i) := by
  change (if true = true ∧ i=d then (A (point N (atRow r 0 true d x i),i))⁻¹
    else A (point N (atRow r 0 true d x i),i)) = mirrorField d A (point N x,i)
  rw [indexed h a b]
  by_cases p : i=d
  · subst i
    simp only [and_self,if_true,parallel]
  simp only [p,and_false,if_false,across _ _ _ p]

#print axioms reflected_coord
#print axioms indexed
#print axioms input_view

end YMCS.Marked.Corner.Clover
