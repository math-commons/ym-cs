import AnalyticLinks
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Prediction Germ
noncomputable section
variable {M : Shape}


lemma sites_equal {D : Type} (f : Site M → D)
    (h : ∀ x i, f (step x i) = f x) (x y : Site M) : f x = f y := by
  have go (z : Site M) (i : Axis) (n : ℕ) : f (z + n • Prediction.d M i) = f z := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul,← add_assoc]
      exact (h _ i).trans ih
  have walk (s : Finset Axis) : f (y + ∑ i ∈ s, ((x-y) i).val • Prediction.d M i) =
      f y := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [sum_insert hi,add_comm (_ • _),← add_assoc,go,ih]
  have a (w : Site M) : (∑ i, (w i).val • Prediction.d M i) = w := by
    funext j
    simp only [Finset.sum_apply,Pi.smul_apply,Prediction.d]
    rw [sum_eq_single j]
    · rw [Pi.single_eq_same,nsmul_eq_mul,mul_one,ZMod.natCast_zmod_val]
    · intro i _ ne
      rw [Pi.single_eq_of_ne (Ne.symm ne),smul_zero]
    · simp
  have t := walk univ
  rw [a,add_sub_cancel] at t
  exact t

end
end YMCS.Torus.Vacuum.Slice.Continuation
