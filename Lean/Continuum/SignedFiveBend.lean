import SignedFivePrice
/-! A pointwise second-order bound for the dimensionless curvature of the partition function. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


lemma determinant_cost {x y z t : ℝ} (v : |x| ≤ 2) (a : |x-y| ≤ 2*t)
    (b : |x-y-(y-z)| ≤ 2*t^2) : |x*z-y^2| ≤ 8*t^2 := by
  have u := mul_le_mul v b (abs_nonneg _) zero_le_two
  have w := pow_le_pow_left₀ (abs_nonneg _) a 2
  rw [← abs_mul] at u
  rw [sq_abs] at w
  rw [show x*z-y^2 = x*(x-y-(y-z)) - (x-y)^2 by ring]
  refine (abs_sub _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg (x-y))]
  nlinarith only [u,w]

theorem bend_cost (k : ℤ) (q : Mesh 1) {i : ℕ} (t : 0 < i) (d : ℕ)
    (e : 1+6*i ≤ (q.sides 2).val) :
    let P := price (beta 1 q.a) k (q.sides 0).val (q.sides 1).val (2*i) ((q.sides 2).val+d)
    bend k q d ≤ 8 * ((d:ℝ) / ((2*i:ℕ):ℝ))^2 / P^2 := by
  intro P
  have a := price_estimates (beta_pos q).le t k (q.sides 0).val (q.sides 1).val d e
  have w := determinant_cost a.1 a.2.1 a.2.2
  have b : 0 < P := Real.exp_pos _
  rw [bend,curvature,← price_ratio (beta_pos q).le k _ _ (2*i)]
  change |(_ / P^2) - 1| ≤ _
  rw [div_sub_one (pow_pos b _).ne',abs_div,abs_of_nonneg (sq_nonneg P)]
  exact div_le_div_of_nonneg_right w (sq_nonneg P)

lemma linear_charge {u A C : ℝ} (h : 0 < A) (c : 0 ≤ C)
    (y : |u| ≤ 8 * (C/A)^2) :
    4 * Real.sqrt (2*|u|) ≤ 16*C/A := by
  have t : Real.sqrt (2*|u|) ≤ 4*C/A := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity, (mul_le_mul_of_nonneg_left y zero_le_two).trans_eq (by ring)⟩
  exact (mul_le_mul_of_nonneg_left t (by norm_num : (0:ℝ) ≤ 4)).trans_eq (by ring)

end YMCS.Marked.Shell.LocalPhase
end
