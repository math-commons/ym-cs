import SourceRate
/-!
# A polynomial rate after the physical normalization and partition division
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace SiteCut

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
variable {N : Shape}

namespace MomentCap
open LocalDet Near Vacuum.Forest

lemma residue_small {q : ℝ} (a : 3 * exp (-q) ≤ 1/2) : residue q ≤ 6 * exp (-q) := by
  set x := 3 * exp (-q)
  have t : 0 ≤ x := by unfold x; positivity
  have u := Real.exp_bound_div_one_sub_of_interval t (by linarith)
  rw [le_div_iff₀ (by linarith)] at u
  change exp x - 1 ≤ _
  have v : 6*exp (-q)=2*x := by unfold x; ring
  rw [v]
  apply le_of_mul_le_mul_right _ (show 0 < 1-x by linarith)
  nlinarith

lemma numeric (n : ℕ) {β : ℝ} (b : 0 < β) {K : ℝ} (t : 0 ≤ K)
    (h : 3 * exp (-(request n β)) ≤ 1/2) :
    residue (request n β) * ((K*β^4)^n) ≤ 6 * K^n / β^2 := by
  refine (mul_le_mul_of_nonneg_right (residue_small h) (by positivity :
    0 ≤ (K*β^4)^n)).trans_eq ?_
  rw [request,Real.exp_neg,Real.exp_nat_mul,Real.exp_log b,mul_pow,← pow_mul,pow_add]
  field_simp

structure Ready (N : Shape) (β : ℝ) (k : ℤ) (m n : ℕ) : Prop where
  even : EvenBox N
  beta : 1 < β
  small : 3 * exp (-(request n β)) ≤ 1/2
  close : residue (request n β) ≤ 1/2
  all : ∀ (P : Field N → ℂ) (x : ℝ), Cost P x →
    ‖regular β k (radiusAt m β) P - expectation β k P‖ ≤ 4 * residue (request n β) * x

lemma ready {W : ℕ → Shape} {β : ℕ → ℝ} (h : Refinement W β) (k : ℤ) {m n : ℕ}
    (v : n ≤ m) : ∀ᶠ j in atTop, Ready (W j) (β j) k m n := by
  obtain ⟨D,p⟩ := prices (show (0:ℝ) < 1 by norm_num)
  obtain ⟨C,c⟩ := h.size
  have q := (request_top n).comp h.grows
  have u := residue_zero.comp q
  have f : Tendsto (fun j => 3 * exp (-(request n (β j)))) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp q).const_mul 3
  filter_upwards [h.even,c,h.grows.eventually (eventually_gt_atTop 1),
    h.grows.eventually (eventually_ge_atTop ((k.natAbs:ℝ)*curvatureCost)),
    h.grows.eventually (payment v k D C),u.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    f.eventually (ge_mem_nhds (by norm_num : (0:ℝ)<1/2))] with i a b d e g x y
  exact ⟨a,d,y,x,fun _ _ s => response a p d.le (sub_nonneg.mpr e) (g _ b) (radius_pos m d) x s⟩

end MomentCap

end SiteCut

#print axioms SiteCut.MomentCap.residue_small
#print axioms SiteCut.MomentCap.numeric
#print axioms SiteCut.MomentCap.ready

end FiveBox
end YMCS.Marked.FiniteLevel
