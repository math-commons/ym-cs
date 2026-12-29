import RealDomains

namespace YMCS.AnalyticHistory
open AbsoluteComposition SpatialCost AbsoluteSeries RowSubstitution Finset
open Occurrence CountableRows Vertices MeasureTheory Evaluation
noncomputable section
open Ward Ward.Path Ward.Link Torus OutputRow

variable {H M : Shape} {ρ : ℝ} {D : Domain H} {B : Domain M}
    {x : Family H} {P : Map H M}

open Scalar

lemma remove_trim (u w : InputValue H) (F : Series (Letter H))
    (a : evaluate u F = evaluate w F) : evaluate u (trim F) = evaluate w (trim F) := by
  apply add_left_cancel (a := entry 0 F)
  rw [test_trim,test_trim,a]

lemma Tracks.transport (t : Tracks D B ρ P) (a : Invariant D ρ x) :
    Invariant B ρ (P.run x) := by
  intro u w h y
  obtain ⟨v,z,q,r,s⟩ := t u w h
  rw [fromRow,← read u _ h.1,← read w _ h.2.1]
  apply remove_trim
  rw [map_sum,map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [read,read,follow P _ h.1 q.1 r,follow P _ h.2.1 q.2.1 s,a _ _ q]

theorem Invariant.more {f : Family H} (a : Invariant D ρ x) (b : Invariant D ρ f) :
    Invariant D ρ (x+f) := by
  intro u w h y
  rw [Pi.add_apply,← read u _ h.1,← read w _ h.2.1,map_add,map_add]
  simp only [read,a _ _ h,b _ _ h]

end
end YMCS.AnalyticHistory
