import CornerFuture

/-!
# Read the reflected half from the last slice at any circumference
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

def endRow (n r : ℕ) (d : Axis) (x : Chart.Index) (i : Axis) : Chart.Index :=
  fun k => if k = d then n-r + (r-x k-if i=d then 1 else 0) else x k

def endView (n r : ℕ) (d : Axis) (U : Input) : Input :=
  fun a => if a.2=d then (U (endRow n r d a.1 a.2,a.2))⁻¹
    else U (endRow n r d a.1 a.2,a.2)

lemma end_cont (n r : ℕ) (d : Axis) : Continuous (endView n r d) := by
  apply continuous_pi
  intro a
  unfold endView
  split <;> fun_prop

lemma end_coord (h : (N d).val = n+1) (g : r ≤ n)
    (a : x d ≤ r) (b : i=d → x d < r) :
    ((endRow n r d x i d:ℕ) : ZMod (N d).val) =
      -(x d:ZMod (N d).val) - 1 - if i=d then 1 else 0 := by
  let j : ℕ := if i=d then 1 else 0
  have p : endRow n r d x i d + x d + 1 + j = (N d).val := by
    rw [h]
    simp only [endRow,if_true,j]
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

lemma end_index (h : (N d).val = n+1) (g : r ≤ n)
    (a : x d ≤ r) (b : i=d → x d < r) :
    point N (endRow n r d x i) =
      if i=d then mirrorSite d (point N x) - Pi.single d 1 else mirrorSite d (point N x) := by
  funext e
  by_cases v : e=d
  · subst e
    have u := end_coord h g a b
    by_cases p : i=d <;> simp [point,pointwise,p] at u ⊢ <;> exact u
  by_cases p : i=d <;> simp [point,pointwise,p,endRow,v]

lemma end_view (h : (N d).val = n+1) (g : r ≤ n) (A : Field N)
    (a : x d ≤ r) (b : i=d → x d < r) :
    endView n r d (input A) (x,i) = input (mirrorField d A) (x,i) := by
  change (if i=d then (A (point N (endRow n r d x i),i))⁻¹
    else A (point N (endRow n r d x i),i)) = mirrorField d A (point N x,i)
  rw [end_index h g a b]
  by_cases p : i=d
  · subst i
    simp only [if_true,parallel]
  simp only [p,if_false,across _ _ _ p]

#print axioms end_cont
#print axioms end_coord
#print axioms end_index
#print axioms end_view

end YMCS.Marked.Corner.Clover
