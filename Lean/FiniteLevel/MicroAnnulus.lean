import MicroRemainder
/-!
# A two-boundary maximum principle for rescaled generating functions
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}
open FiveBox.SiteCut FiveBox.LocalDet Torus.Vacuum.Forest
variable {D c : ℝ}
open Mirror.Perturb
namespace Micro
variable {z : ℂ} {f : ℂ → ℂ} {R t : ℝ}

open Metric

theorem ring_bound (h : Differentiable ℂ f) (a : 0 < t) (b : 0 < R) (m : ℕ)
    (e : ∀ w : ℂ, ‖w‖ = t → ‖f w‖ ≤ C * t^m)
    (g : ∀ w : ℂ, ‖w‖ = R → ‖f w‖ ≤ C * R^m)
    (u : t ≤ ‖z‖) (v : ‖z‖ ≤ R) :
    ‖f z‖ ≤ C * ‖z‖^m := by
  let S := (closedBall (0:ℂ) R) ∩ (ball (0:ℂ) t)ᶜ
  have p : IsClosed S := isClosed_closedBall.inter isOpen_ball.isClosed_compl
  have y : DifferentiableOn ℂ (fun w => f w / w^m) (closure S) := by
    rw [p.closure_eq]
    intro w q
    have w₀ : w ≠ 0 := by
      intro r
      exact q.2 (r.symm ▸ mem_ball_self a)
    exact ((h w).div (show DifferentiableAt ℂ (fun y : ℂ => y^m) w by fun_prop) (pow_ne_zero _ w₀)).differentiableWithinAt
  have d : z ∈ closure S := by
    rw [p.closure_eq]
    simpa only [S,Set.mem_inter_iff,mem_closedBall,Set.mem_compl_iff,mem_ball,dist_zero_right,
      not_lt] using And.intro v u
  have r : ‖f z / z^m‖ ≤ C := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le
      (isBounded_closedBall.subset Set.inter_subset_left) y.diffContOnCl ?_ d
    intro w x
    rw [norm_div,norm_pow]
    rcases frontier_inter_subset _ _ x with q|q
    · have j := q.1
      rw [frontier_closedBall _ b.ne',mem_sphere,dist_zero_right] at j
      rw [j,div_le_iff₀ (pow_pos b m)]
      exact g w j
    have j := q.2
    rw [frontier_compl,frontier_ball _ a.ne',mem_sphere,dist_zero_right] at j
    rw [j,div_le_iff₀ (pow_pos a m)]
    exact e w j
  rwa [norm_div,norm_pow,div_le_iff₀ (pow_pos (a.trans_le u) m)] at r

#print axioms ring_bound

end Micro

end YMCS.Marked.FiniteLevel.Flow
