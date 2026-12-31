import JetOuterScales
/-!
# Replacing the full imaginary part by a finite band of linear terms

The number of surviving terms can be fixed before taking either limit.
The discrepancy away from this band can be made an arbitrarily small
fraction of the leading scale z.
-/
set_option autoImplicit false
noncomputable section
open Finset Real
open scoped Classical
namespace YMCS.Marked.XJ.Match.Compatible.Cluster.History
open PairStep PairStep.Inherited PairStep.Inherited.Transport
variable {k : ℤ} {p : Controls} {z : ℝ} {start : Sample} (h : History k p z start)


open YMCS.Curvature.Jet
variable (v : h.Charts)
variable {R : ℝ} (b : h.Projections v R)

open YMCS.Curvature.Scales
variable {a : ℝ}


def localLinear (a : ℝ) := ∑ i ∈ h.window a, (b i).scalar

theorem linear_cost (hz : 0 < z) (hR : 0 ≤ R) (u : Finset (Fin (h.n+1))) :
    (∑ i ∈ u, |(h.increment i).im - (b i).scalar|) ≤ oddPrice p R * z^2 := by
  have e := (h.expansion v hz).2.2
  have t := add_le_add e (h.nonlinear v b hz hR)
  rw [← sum_add_distrib] at t
  refine (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => abs_nonneg _)).trans
    (le_trans (sum_le_sum fun i _ => ?_) (t.trans_eq ?_))
  · refine (abs_sub_le _ _ _).trans (add_le_add ?_ le_rfl)
    rw [← Complex.sub_im]
    exact Complex.abs_im_le_norm _
  unfold oddPrice
  ring

theorem window_error (hz : 0 < z) (hR : 0 ≤ R) (ha : 0 ≤ a) :
    |start.read.im - h.localLinear v b a| ≤ oddPrice p R*z^2 + p.rough*z^3 + outer p R*a*z := by
  have x := (Complex.abs_im_le_norm _).trans (h.transfer hz)
  have y := (abs_sum_le_sum_abs _ _).trans (h.linear_cost v b hz hR (h.window a))
  have d := (abs_sum_le_sum_abs _ _).trans (h.small_large v hz ha hR b)
  rw [Complex.sub_im,Complex.im_sum] at x
  rw [sum_sub_distrib] at y
  have e := sum_add_sum_compl (h.window a) (fun i => (h.increment i).im)
  rw [← e] at x
  unfold localLinear
  refine le_trans (le_of_eq ?_) ((abs_add_le _ _).trans
    (add_le_add ((abs_add_le _ _).trans (add_le_add y x)) d))
  congr 1
  ring

#print axioms window_error
end YMCS.Marked.XJ.Match.Compatible.Cluster.History
end
