import ShrinkSeries

open Filter Finset Topology
open scoped Classical
namespace YMCS.ClassicalTail
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation Degrees ImplicitRows
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    {d K C ρ ε : ℝ}


variable {X Z : I → Series J} (x : Y) (F : Series I)

lemma move_cost (a : Rows p q hr (1/2) X) :
    cost (w q hr {x}) (subst F X) ≤ cost (w p hr {x}) F := by
  have b := move q hr p hr {x} id F X (fun _ _ => le_rfl)
    (fun i => (a i).trans (by norm_num))
  rwa [Set.image_id] at b

lemma difference (a : Rows p q hr (1/2) X) (b : Rows p q hr (1/2) Z)
    (e : 0 ≤ ε) (c : Rows p q hr ε (X-Z)) :
    cost (w q hr {x}) (subst F X - subst F Z) ≤ cost (w p hr {x}) F * (2*ε) := by
  have t := vary q hr p hr {x} id F Z X (fun _ _ => le_rfl)
    (by norm_num : (1:ℝ)/2 < 1) e a (fun i => (b i).trans (by norm_num)) c
  rwa [Set.image_id,show ε/(1-1/2) = 2*ε by ring] at t

theorem quadratic (s : 0 < d) (u : d ≤ 1)
    (a : Rows p q hr (d/2) X) (b : Rows p q hr (d/2) Z)
    (e : 0 ≤ ε) (c : Rows p q hr ε (X-Z)) :
    cost (w q hr {x}) (subst (fromDegree 2 F) X - subst (fromDegree 2 F) Z) ≤
      cost (w p hr {x}) F * (2*d*ε) := by
  have v : d⁻¹*(d/2) = 1/2 := by field_simp
  have y := divided _ _ _ s a
  have z := divided _ _ _ s b
  have m := divided _ _ _ s c
  rw [v] at y z
  rw [smul_sub] at m
  have j := difference _ _ _ x (dilate d (fromDegree 2 F)) y z (by positivity) m
  rw [← dilate_law s.le u,← dilate_law s.le u,smul_inv_smul₀ s.ne',smul_inv_smul₀ s.ne'] at j
  refine j.trans ((mul_le_mul_of_nonneg_right (dilate_cost s.le u _ _ _) (by positivity)).trans_eq ?_)
  field_simp

end
end YMCS.ClassicalTail
