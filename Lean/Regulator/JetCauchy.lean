import JetChain
/-! One and two real derivatives of bounded complex series. The bounds
are independent of the number of letters. -/
set_option autoImplicit false
open Filter Topology Finset
open scoped ContDiff
noncomputable section
namespace YMCS.Pointwise
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {f g : E → F} {I : Type} {v : I → E} {d : Prop} {U V : ℝ}

open Metric

lemma cauchy_half {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y] {H : X → Y}
    {x : X} (a : AnalyticOnNhd ℂ H (ball x (1/2)))
    (h : ∀ y ∈ ball x (1/2), ‖H y‖ ≤ U) :
    ‖fderiv ℂ H x‖ ≤ 4*U := by
  rw [show 4*U = 2*U/(1/2) by ring]
  apply Complex.norm_fderiv_le_div_of_mapsTo_ball _ _ (by norm_num)
  · exact fun y hy => (a y hy).differentiableAt.differentiableWithinAt
  intro y hy
  rw [mem_closedBall,dist_eq_norm,two_mul]
  exact (norm_sub_le _ _).trans (add_le_add (h _ hy) (h _ (mem_ball_self (by norm_num))))

lemma cauchy_two {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [NormedSpace ℝ X] [IsScalarTower ℝ ℂ X] {H : X → ℂ}
    (a : AnalyticOnNhd ℂ H (ball 0 1))
    (h : ∀ z ∈ ball 0 1, ‖H z‖ ≤ U) :
    ‖fderiv ℝ H 0‖ ≤ 4*U ∧ ‖fderiv ℝ (fderiv ℝ H) 0‖ ≤ 16*U := by
  have r : ball (0:X) (1/2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have m (x : X) (hx : x ∈ ball (0:X) (1/2)) : ‖fderiv ℂ H x‖ ≤ 4*U := by
    have d : ball x (1/2) ⊆ ball 0 1 := by
      intro y hy
      rw [mem_ball] at hx hy ⊢
      exact (dist_triangle y x 0).trans_lt (by linarith)
    exact cauchy_half (a.mono d) fun y hy => h y (d hy)
  have k (n : ℕ) : ‖iteratedFDeriv ℝ n H 0‖ = ‖iteratedFDeriv ℂ n H 0‖ := by
    have g : ContDiffAt ℂ n H 0 := (a 0 (mem_ball_self (by norm_num))).contDiffAt
    rw [← g.restrictScalars_iteratedFDeriv]
    rfl
  constructor
  · rw [← norm_iteratedFDeriv_one,k,norm_iteratedFDeriv_one]
    exact m _ (mem_ball_self (by norm_num))
  rw [← norm_iteratedFDeriv_one,norm_iteratedFDeriv_fderiv,k,← norm_iteratedFDeriv_fderiv,
    norm_iteratedFDeriv_one]
  exact (cauchy_half (a.fderiv.mono r) m).trans_eq (by ring)
end YMCS.Pointwise
end
