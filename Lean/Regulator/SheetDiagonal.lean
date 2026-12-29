import SheetFiber
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned Conditioning
namespace Sheets

variable {I J E : Type} [DecidableEq I] [NormedAddCommGroup E] {R b N : ℝ}
    {P h : (I → E) → ℝ} {H : I → I → ℝ} {a : I → ℝ}
    {proj : I → J} {d : ℕ} {z : E} {x : I → E}
variable [Fintype I] [InnerProductSpace ℝ E] {A : Cover I J N}
variable [DecidableEq J]

/-- The whole fiber update divided by d differs from a single site
update by a weighted row tail. The estimate has no factor d. -/
lemma diagonal (t : Tame A b R P H) (deg : Degree A.proj d)
    (symm : Exchange A.proj R P) (hb : 0 ≤ b) (cap : R^2 ≤ exp (b*N/2))
    (i : I) {y : J → E} (hy : y ∈ box J R) (hz : z ∈ closedBall (0:E) R) :
    |(sectionAt (lower d A.proj P) (A.proj i) y z - sectionAt P i (pull A.proj y) z) -
      (lower d A.proj P y - P (pull A.proj y))| ≤ 2*exp (-(b*N/2)) := by
  let x := pull A.proj y
  let B := fiber A.proj i
  let f (S : Finset I) := P (paint x z S) - S.card * bump P i z x
  have w : ∀ S ⊆ B, ∀ j ∈ B, j ∉ S →
      |f (insert j S) - f S| ≤ 2*exp (-(b*N/2)) := by
    intro S h j m n
    have e := (in_fiber i j).mp m
    have a := cluster t hb cap (pull_in hy A.proj) hz n
      (fun k hk => e.trans ((in_fiber i k).mp (h hk)).symm)
    refine le_trans (le_of_eq ?_) a
    unfold f bump x
    rw [add_site,card_insert_of_notMem n,Nat.cast_add,Nat.cast_one,symm j i e _ hy z hz]
    congr 1
    ring
  have p : 0 < (d:ℝ) := by exact_mod_cast deg.1
  have u := walk (f := f) (a := fun _ => 2*exp (-(b*N/2))) w (Finset.Subset.refl B)
  simp only [f,B,deg.2,blank,card_empty,Nat.cast_zero,zero_mul,sub_zero,sum_const,nsmul_eq_mul] at u
  rw [sectionAt,sectionAt,lower,lower,layer]
  apply le_trans (le_of_eq ?_) ((div_le_iff₀ p).mpr (u.trans_eq (mul_comm _ _)))
  rw [← abs_of_pos p,← abs_div,abs_of_pos p]
  unfold bump x
  congr 1
  field_simp
  ring

end Sheets
end YMCS.Gibbs
end
