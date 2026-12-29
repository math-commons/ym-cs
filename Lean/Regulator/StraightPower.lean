import StraightSeam
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

open Cells
variable {l : ℕ+} {M : Shape} {i j : Axis}

open Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving.Retained
open Schur.Estimate
variable (y : Site M) (a : State M) (V : Field M)

lemma short_power (i : Axis) {n : ℕ} (h : n < l.val) (b : State (fine l M)) :
    (flight (spread l V) i ^ n) (anchor l a) b =
      if (along l a.1 i n,a.2) = b then 1 else 0 := by
  induction n generalizing b with
  | zero => rw [pow_zero,one_apply,anchor,along_zero]
  | succ n ih =>
    rw [pow_succ,mul_apply]
    simp only [ih (by omega : n < l.val),ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,
      if_true]
    exact at_flight a V i h b

lemma start_inj (l : ℕ+) (M : Shape) : Function.Injective (start (M := M) l) :=
  Function.LeftInverse.injective (fun y => parent_start (l := l) y)

lemma full_power (i : Axis) {n : ℕ} (h : n+1 = l.val) (b : State M) :
    (flight (spread l V) i ^ (n+1)) (anchor l a) (anchor l b) = flight V i a b := by
  rw [pow_succ,mul_apply]
  simp only [short_power a V i (by omega : n < l.val),ite_mul,one_mul,zero_mul,
    sum_ite_eq,mem_univ,if_true]
  simp only [anchor,flight,of_apply,shift,last_sign a.1 i h,last_link a.1 V i h,
    along_step,h,along_end,(start_inj l M).eq_iff]

lemma power_block (l : ℕ+) (i : Axis) :
    takeBlock l M (flight (spread l V) i ^ l.val) = flight V i := by
  obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero l.property.ne'
  ext a b
  exact (congrArg (fun j => (flight (spread l V) i ^ j) (anchor l a) (anchor l b)) h).trans
    (full_power a V i h.symm b)

lemma star_block (A : Kernel (fine l M)) :
    takeBlock l M (star A) = star (takeBlock l M A) := rfl
end
end YMCS.Torus.WilsonFree.Layers
