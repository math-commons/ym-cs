import UniformDensities
import CarryLog

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open scoped Classical
noncomputable section

open Evaluation
variable {I X ι : Type*} [Fintype I] [DecidableEq I] [Fintype ι]
    (D : I → Series X) (b : ι → I) (R : ι → Series X)
    (W : I → Weight (X →₀ ℕ))

def raw (y : I) := D y + ∑ x ∈ univ.filter (fun x => b x = y), R x
def fresh (y : I) := trim (raw D b R y)
def scalar := ∑ y, entry 0 (raw D b R y)

lemma test_trim (F : Series X) (u : Value (X →₀ ℕ)) :
    entry 0 F + evaluate u (trim F) = evaluate u F := by
  have h : evaluate u (atom 0 (entry 0 F)) = entry 0 F := by
    change test u _ = _
    rw [basis_eval,u.zero,one_mul]
  rw [trim_eq,map_sub,h,add_sub_cancel]

/-- The scalar removal is reversible even at complex values. The
remaining determinant and normalization factors are kept in D. -/
theorem regroup (u : Value (X →₀ ℕ)) :
    scalar D b R + ∑ y, evaluate u (fresh D b R y) =
      (∑ y, evaluate u (D y)) + ∑ x, evaluate u (R x) := by
  rw [scalar,← sum_add_distrib]
  simp only [fresh,test_trim]
  simp only [raw,map_add,map_sum,sum_add_distrib,sum_fiberwise]

omit [Fintype I] in
theorem small {C E : ℝ} (d : ∀ i, cost (W i) (D i) ≤ C)
    (e : ∀ x, cost (W (b x)) (R x) ≤ E)
    (pack : ∀ i, (univ.filter (fun x => b x = i)).card * E ≤ 1) (y : I) :
    cost (W y) (fresh D b R y) ≤ C+1 := by
  refine (no_loss _ _).trans ((addCost _ _ _).trans (add_le_add (d _) ?_))
  refine (sumCost _ _ _).trans ?_
  refine le_trans (sum_le_sum (g := fun _ => E) ?_) ?_
  · intro x hx
    have he := e x
    rw [(mem_filter.mp hx).2] at he
    exact he
  · rw [sum_const,nsmul_eq_mul]; exact pack _

end
end YMCS.AnalyticHistory
