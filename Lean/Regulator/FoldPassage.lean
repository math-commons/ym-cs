import FoldClimb
import FoldRoom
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

lemma pass_size (q : 0 < r) (h : Small r U) (a : roomier M K)
    (e : 0 ≤ ε) (f : near U x (6*K+2) ε) (u : (6*K:ℕ)*ε ≤ r) {j : ℕ} (z : j ≤ K) :
    Small (3*r) (rotate (center U x j) U) := by
  have w : roomier M j := fun i => by have := a i; omega
  have m : near U x (6*j+2) ε := fun p k => f p (by omega)
  refine small_mono (wide q h w e m) ?_
  have t : (6*j:ℕ) ≤ (6*K:ℕ) := by omega
  linarith only [u,mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr t) e]

def atRow (ρ : ℝ) (F : Series (Letter M)) (V : Field M) :=
  evaluateReal F (logAngles ρ V)

/-- Neither a large frame nor its logarithm is used as an analytic variable.
A single extra tent radius changes a walk by at most twelve local increments. -/
theorem passage (c : Room ρ b r) {F : Series (Letter M)} (v : Gauge F ρ)
    (h : Small r U) (a : roomier M K) (e : 0 ≤ ε) (f : near U x (6*K+2) ε)
    (u : (6*K:ℕ)*ε ≤ r) : atRow ρ F U = atRow ρ F (rotate (center U x K) U) := by
  suffices ∀ j ≤ K, atRow ρ F U = atRow ρ F (rotate (center U x j) U) from this K le_rfl
  intro j z
  induction j with
  | zero =>
    have y : rotate (1 : Frames M) U = U := by ext; simp [rotate]
    rw [frame_zero,y]
  | succ j ih =>
    let g := center U x (j+1) * (center U x j)⁻¹
    have b : ∀ i, op.d (g i) 1 < 24*r := by
      intro i
      have d := between c.width h e f u z i
      rw [deq,dist_comm,← deq] at d
      rw [← op.right (center U x j i) (g i) 1,one_mul]
      simpa only [g,Pi.mul_apply,Pi.inv_apply,inv_mul_cancel_right] using d
    have w : rotate g (rotate (center U x j) U) =
        rotate (center U x (j+1)) U := by
      funext i
      simp only [rotate,g,Pi.mul_apply,Pi.inv_apply]
      group
    have y := c.rotation v b (pass_size c.width h a e f u (Nat.le_of_succ_le z))
    rw [w] at y
    exact (ih (Nat.le_of_succ_le z)).trans y

end
end YMCS.Torus.Vacuum.Forest.Fold
