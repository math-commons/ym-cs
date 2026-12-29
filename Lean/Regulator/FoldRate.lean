import FoldPeel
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

include c d g₀ v nil p row tail innerPrice

theorem anchored_estimate (h : b ≤ 1) (m : Small r U) (u : roomier M R) :
    B * ‖atRow ρ F U‖ ≤
      (∑ j ∈ range R, term (weights G μ) U x j) + weights G μ R*r^2 := by
  obtain ⟨K,k,b₀,t⟩ := largest U x c.width R
  let V := rotate (center U x K) U
  have a : roomier M K := fun i => by have := u i; omega
  have j : Small (3*r) V :=
    pass_size c.width m a (Real.sqrt_nonneg _) (cost_near U x _) b₀ le_rfl
  let D := fun i => selected F (logAngles ρ V) Prod.fst x (fun n => n = i)
  have y : B * ‖∑ i ∈ range K, D i‖ ≤ ∑ i ∈ range K, term (weights G μ) U x i := by
    refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) p.le).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun i z => inner_bound c d v nil p row innerPrice j h ?_
    exact fun _ y₀ i => nested i y₀ a (mem_range.mp z) (Real.sqrt_nonneg _) (cost_near U x _)
  have size (i) : |logAngles ρ V i| ≤ 1 :=
    (Real.norm_eq_abs _).symm.trans_le ((norm_le_pi_norm _ _).trans ((c.field j).1.trans h))
  have w : B * ‖atRow ρ F V - ∑ i ∈ range K, D i‖ ≤ weights G μ K * r^2 := by
    unfold atRow D
    rw [peel F size Prod.fst x K,weights,mul_assoc]
    refine (mul_le_mul_of_nonneg_left (shell_tail d.le size row) p.le).trans ?_
    exact (le_of_eq (by field_simp : B * (Real.exp (-(μ*K)) * (C/B)) =
      Real.exp (-(μ*K))*C)).trans (mul_le_mul_of_nonneg_left tail (Real.exp_pos _).le)
  have q := mul_le_mul_of_nonneg_left
    (norm_sub_norm_le (atRow ρ F V) (∑ i ∈ range K, D i)) p.le
  rw [passage c v m a (Real.sqrt_nonneg _) (cost_near U x _) b₀]
  refine le_trans (b := (∑ j ∈ range K, term (weights G μ) U x j) + weights G μ K*r^2)
    (by change B * ‖atRow ρ F V‖ ≤ _; linarith only [q,w,y]) ?_
  by_cases z : K = R
  · rw [z]
  have e := t.resolve_left z
  have a₁ := partial_sum (U := U) (x := x) (weights_nn g₀ μ) (show K+1 ≤ R by omega)
  rw [sum_range_succ] at a₁
  exact le_add_of_le_of_nonneg ((add_le_add_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ c.width.le e.le 2) (weights_nn g₀ μ K))
      _).trans a₁) (mul_nonneg (weights_nn g₀ μ R) (sq_nonneg _))

end
end YMCS.Torus.Vacuum.Forest.Fold
