import Descent4G

/-!
# Exact discrete Stokes formula for the segments used by prediction
-/
set_option autoImplicit false
noncomputable section
namespace YMCS.Descent.Stokes
open Torus Torus.Cells TreeQuotient Finset
open scoped Classical
variable {X : Type} [AddCommGroup X] {M : Shape} {l : ℕ+}


def lineSum (d : Axis → X) (a : TreeQuotient.Field X Axis) (x : X) (i : Axis) (n : ℕ) :=
  ∑ p ∈ range n, a (x + p • d i) i

lemma run (d : Axis → X) (a : TreeQuotient.Field X Axis) (x : X) (i : Axis) (n : ℕ) :
    path d a x (segment i n) = lineSum d a x i n := by
  induction n generalizing x with
  | zero => simp [lineSum,TreeQuotient.segment,path]
  | succ n ih =>
    rw [TreeQuotient.segment,List.replicate_succ,path,← TreeQuotient.segment,ih]
    simp only [lineSum,sum_range_succ',edge,signed,Bool.false_eq_true,if_false,zero_smul,
      add_zero,succ_nsmul]
    rw [add_comm]
    congr 1
    apply sum_congr rfl
    intro k _
    rw [add_right_comm,add_assoc]

lemma column (d : Axis → X) (a : TreeQuotient.Field X Axis) (x : X) (i j : Axis) (n : ℕ) :
    ∑ p ∈ range n, curl d a (x+p • d i) i j =
      lineSum d a x i n - lineSum d a (x+d j) i n +
      (a (x+n • d i) j - a x j) := by
  let g := fun p : ℕ => a (x+p • d i) j
  have e : ∑ p ∈ range n, (g (p+1)-g p) = a (x+n • d i) j - a x j := by
    rw [sum_range_sub]
    simp [g]
  rw [← e,lineSum,lineSum]
  simp only [← sum_sub_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro p _
  simp only [curl,g,succ_nsmul,← add_assoc]
  rw [add_right_comm x (p • d i) (d j)]
  abel

theorem square (d : Axis → X) (a : TreeQuotient.Field X Axis)
    (x : X) (i j : Axis) (n : ℕ) :
    ∑ q ∈ range n, ∑ p ∈ range n, curl d a (x+q • d j+p • d i) i j =
      lineSum d a x i n + lineSum d a (x+n • d i) j n -
      lineSum d a (x+n • d j) i n - lineSum d a x j n := by
  let g (q : ℕ) := lineSum d a (x+q • d j) i n
  have e : ∑ q ∈ range n, (lineSum d a (x+q • d j) i n -
        lineSum d a (x+q • d j+d j) i n) =
      lineSum d a x i n - lineSum d a (x+n • d j) i n := by
    have t := congrArg Neg.neg (sum_range_sub g n)
    simpa only [g,succ_nsmul,← add_assoc,zero_smul,add_zero,← sum_neg_distrib,
      neg_sub] using t
  simp only [column,sum_add_distrib,e]
  have z : (∑ q ∈ range n, (a (x+q • d j+n • d i) j - a (x+q • d j) j)) =
      lineSum d a (x+n • d i) j n - lineSum d a x j n := by
    rw [sum_sub_distrib,lineSum,lineSum]
    congr 1
    exact sum_congr rfl fun q _ => by rw [add_right_comm]
  rw [z]
  abel

#print axioms run
#print axioms column
#print axioms square

end YMCS.Descent.Stokes
