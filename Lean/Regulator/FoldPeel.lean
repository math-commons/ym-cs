import FoldPassage
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical Matrix.Norms.L2Operator
namespace YMCS.Torus.Vacuum.Forest.Fold
open Slice Comparison YMCS.LatticePaths YMCS.Torus.Vacuum.Germ Prediction
open ScoreRows.Propagation.Assembly.Moving
open YMCS.Ward YMCS.Ward.Path YMCS.Ward.Link
open YMCS.AbsoluteComposition YMCS.AbsoluteSeries YMCS.SpatialCost
open YMCS.Degrees YMCS.SeriesGradient
open Slice.Continuation
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε t b ρ L : ℝ}
variable {x y : Site M} {g : Frames M} {μ C : ℝ}

variable {B G : ℝ} {F : Series (Letter M)}
variable (c : Room ρ b r) (d : 0 < μ) (g₀ : 0 ≤ G)
  (v : Gauge F ρ) (nil : Scalar.value F 0 = 0)
  (p : 0 < B)
  (row : YMCS.SpatialCost.cost (weight (fun i : Letter M => i.1) x d.le) F ≤ C/B)
  (tail : C ≤ G*r^2) (innerPrice : C*(2/ρ)^2 ≤ G)

include c d v nil p row innerPrice in
lemma inner_bound (m : Small (3*r) V) (h : b ≤ 1) {i : ℕ}
    (k : ∀ y, inner x (i+1) y → ∀ j, op.d (V (y,j)) 1 ≤ radius U x (i+1)) :
    B * ‖selected F (logAngles ρ V) Prod.fst x (fun j => j = i)‖ ≤
      term (weights G μ) U x i := by
  have a := c.pos
  have size (j) : |logAngles ρ V j| ≤ 1 :=
    (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ _).trans
      ((c.field m).1.trans h))
  have z (m) (e : entry m F ≠ 0) : 2 ≤ deg m :=
    le_of_not_gt fun g => e (Link.no_linear a.ne' v nil _ g)
  have y (j : Letter M) (e : inner x (i+1) j.1.1) :
      |logAngles ρ V j| ≤ 2/ρ * radius U x (i+1) := by
    rw [logAngles,coordinates,Function.comp_apply,abs_div,abs_of_pos a,div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (((c.log3 (m j.1)).2 j.2).trans
      (mul_le_mul_of_nonneg_left (k _ e _) (by norm_num))) a.le
  refine (mul_le_mul_of_nonneg_left (shell_inner d.le size z row
    (mul_nonneg (by positivity) (radius_nn U x _)) y) p.le).trans ?_
  rw [term,weights,mul_pow]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (a := Real.exp (-(μ*i))) innerPrice
      (Real.exp_pos _).le) (sq_nonneg _))
  field_simp

end
end YMCS.Torus.Vacuum.Forest.Fold
