import ClosedRows

open Filter Finset Topology
open scoped Classical NNReal
namespace YMCS.ImplicitRows
noncomputable section
open AbsoluteSeries AbsoluteComposition SpatialCost RowSubstitution Evaluation
variable {I J Y : Type} [PseudoMetricSpace Y] [Finite Y]
    (p : I → Y) (q : J → Y) {r : ℝ} (hr : 0 ≤ r)
    (A : I → Series J) (N : I → Series (I ⊕ J)) (T : J → Series J)

theorem norm_variation {X Z : Type} (F : Series X) (R S : X → Series Z) {d : ℝ}
    (a : ∀ i, ‖R i‖ ≤ 1/2) (b : ∀ i, ‖S i‖ ≤ 1/2) (e : 0 ≤ d)
    (h : ∀ i, ‖R i - S i‖ ≤ d) :
    ‖subst F R - subst F S‖ ≤ ‖F‖ * (2*d) := by
  let p : Z → Unit := fun _ => ()
  let q : X → Unit := fun _ => ()
  have t := vary p (le_rfl : (0:ℝ) ≤ 0) q le_rfl {()} id F S R (fun _ _ => le_rfl)
    (by norm_num : (1:ℝ)/2 < 1) e (fun i => by rw [flat]; exact a i)
    (fun i => by rw [flat]; exact (b i).trans (by norm_num)) (fun i => by rw [flat]; exact h i)
  rw [Set.image_id,flat,flat,show d/(1-1/2) = 2*d by ring] at t
  exact t

variable {p q hr A N T} (u : Small p q hr A N T)
    {X Z : I → Series J}
    (a : Rows p q hr (1/2) X) (b : Rows p q hr (1/2) Z)

include u a in
theorem inside : Rows p q hr (1/2) (step A N T X) := by
  intro i
  have e := move q hr (Sum.elim p q) hr {p i} id (N i) (Sum.elim X T) (fun _ _ => le_rfl)
    (fun k => (joins u.external a k).trans (by norm_num))
  rw [Set.image_id] at e
  exact (addCost _ _ _).trans ((add_le_add (u.source i)
    (e.trans (u.nonlinear i))).trans (by norm_num))

include u a b in
theorem contracts [Fintype I] :
    dist (step A N T X) (step A N T Z) ≤ (1/2) * dist X Z := by
  simp only [dist_eq_norm]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr ?_
  intro i
  rw [Pi.sub_apply,step,step,add_sub_add_left_eq_sub]
  have e : ∀ j, ‖Sum.elim X T j - Sum.elim Z T j‖ ≤ ‖X-Z‖ := by
    rintro (k|j)
    · exact norm_le_pi_norm (X-Z) k
    simp
  have g := norm_variation (N i) _ _ (row_norm _ _ _ _ (joins u.external a))
    (row_norm _ _ _ _ (joins u.external b)) (norm_nonneg _) e
  exact g.trans (by nlinarith [row_norm _ _ _ _ u.nonlinear i,norm_nonneg (X-Z)])

end
end YMCS.ImplicitRows
