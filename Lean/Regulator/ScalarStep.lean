import IntegralRow

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Occurrence CountableRows Vertices MeasureTheory Evaluation
noncomputable section
open Ward Ward.Path Ward.Link Torus OutputRow

variable {H M : Shape} (P : Map H M) (x : Family H) (f : Family M)

/-- Log constant removed by centering the transported old family. -/
def dropped := ∑ i, entry 0 (subst (x i) P.rows)

def total (x : Family H) (u : InputValue H) := ∑ i, evaluate u (x i)

def oldAt (u : InputValue M) := ∑ i, evaluate u (subst (x i) P.rows)

lemma restore (u : InputValue M) :
    dropped P x + total (P.run x) u = oldAt P x u := by
  let A := fun i => subst (x i) P.rows
  have he (y) : evaluate u (P.run x y) =
      ∑ i ∈ univ.filter (fun i => P.dest i = y), evaluate u (trim (A i)) := by
    rw [fromRow,map_sum,map_sum]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext i
    simp only [mem_filter]
  unfold total
  simp_rw [he]
  rw [sum_fiberwise]
  unfold dropped
  rw [← sum_add_distrib]
  exact sum_congr rfl fun i _ => test_trim (A i) u

theorem step_identity {s ρ L : ℝ} {hs : 0 < s}
    {z : ℂ} {Z : InputValue M → ℂ} (a : IntegralRow hs ρ L f z Z)
    (u : InputValue M) :
    Complex.exp ((dropped P x + z) + total (P.run x + f) u) =
      Complex.exp (oldAt P x u) * Z u := by
  have h : total (P.run x + f) u = total (P.run x) u + total f u := by
    simp only [total,Pi.add_apply,map_add,sum_add_distrib]
  rw [h,add_add_add_comm,restore,Complex.exp_add]
  exact congrArg _ (a.proof.2 u)

end
end YMCS.AnalyticHistory
