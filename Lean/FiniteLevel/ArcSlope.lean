import DiskBoth
/-!
# Divided differences of an analytic disk function with small samples
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i : ℕ} {x y t s h d D B R C b ε : ℝ}

open Five
variable {F : Box}

namespace Arc
open Metric

variable {f : ℂ → ℂ} {M : ℝ}

lemma step {z w : ℂ} (a : ‖f z‖ ≤ M) (b : ‖f w‖ ≤ B)
    (c : 0 < d) (e : d ≤ ‖z-w‖) :
    ‖dslope f w z‖ ≤ (M+B)/d := by
  rw [le_div_iff₀ c,mul_comm]
  calc
    _ ≤ ‖z-w‖ * ‖dslope f w z‖ := mul_le_mul_of_nonneg_right e (norm_nonneg _)
    _ = ‖f z-f w‖ := by rw [← norm_smul, sub_smul_dslope]
    _ ≤ M+B := (norm_sub_le _ _).trans (add_le_add a b)

lemma next (a : DifferentiableOn ℂ f (closedBall 0 1))
    (m : ∀ z ∈ closedBall (0:ℂ) 1, ‖f z‖ ≤ M)
    (j : 1 ≤ M) (u : 0 ≤ h) (v : h ≤ ε) (w : ε ≤ 1/2)
    (e : ‖f h‖ ≤ ε) :
    DifferentiableOn ℂ (dslope f h) (closedBall 0 1) ∧
    ∀ z ∈ closedBall (0:ℂ) 1, ‖dslope f h z‖ ≤ M*(1+4*ε) := by
  have p : 0 ≤ ε := u.trans v
  have h₀ : ‖(h:ℂ)‖ = h := by rw [Complex.norm_real,Real.norm_of_nonneg u]
  have t : closedBall (0:ℂ) 1 ∈ 𝓝 (h:ℂ) := closedBall_mem_nhds_of_mem
    (by rw [mem_ball,dist_zero_right,h₀]; linarith)
  have diff := (Complex.differentiableOn_dslope t).mpr a
  refine ⟨diff,fun z l => ?_⟩
  refine Complex.norm_le_of_forall_mem_frontier_norm_le
    (isBounded_closedBall (x:=(0:ℂ)) (r:=1))
    ⟨diff,by rw [isClosed_closedBall.closure_eq]; exact diff.continuousOn⟩
    ?_ (subset_closure l)
  intro y r
  rw [frontier_closedBall _ one_ne_zero,mem_sphere,dist_zero_right] at r
  have c : 0 < 1-ε := by linarith
  have k : 1-ε ≤ ‖y-(h:ℂ)‖ := by
    have x := norm_sub_norm_le y (h:ℂ)
    rw [r,h₀] at x
    linarith
  refine (step (m y (by rw [mem_closedBall,dist_zero_right,r])) e c k).trans ?_
  rw [div_le_iff₀ c]
  have k₁ : ε ≤ M*ε := le_mul_of_one_le_left p j
  calc
    _ ≤ M*(1+ε) := by linarith
    _ ≤ M*((1+4*ε)*(1-ε)) := mul_le_mul_of_nonneg_left (by nlinarith) (by linarith)
    _ = _ := by ring

lemma recover (a : 0 ≤ x) (b : x ≤ t) (c : 0 ≤ h) (d : h ≤ t) :
    ‖f x‖ ≤ ‖f h‖ + t*‖dslope f h x‖ := by
  have e : ‖(x:ℂ)-h‖ ≤ t := by
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_le]
    constructor <;> linarith
  calc
    _ ≤ ‖f h‖ + ‖f x - f h‖ := by simpa using norm_add_le (f h) (f x-f h)
    _ = ‖f h‖ + ‖(x:ℂ)-h‖ * ‖dslope f h x‖ := by rw [← norm_smul,sub_smul_dslope]
    _ ≤ _ := by gcongr

#print axioms step
#print axioms next
#print axioms recover
end Arc
end YMCS.Marked.FiniteLevel.ThinDisk
