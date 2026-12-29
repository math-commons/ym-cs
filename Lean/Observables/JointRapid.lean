import JointGuard

/-!
# The weighted guard closes the square iteration
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Five.Exterior.Slab.Band
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
variable {F : Box} {x y z t s K L R ε δ α μ : ℝ} {n : ℕ}
variable {P : Period → ℝ} {k : ℤ} {g : ℝ} {X : ℕ → ℝ} {f : ℝ → ℝ}
open YMCS.Marked InfiniteBox
variable {l : ℕ} {S : ℝ}
variable {d : ℕ}
variable {W : ℕ → ℝ} {B C D e b : ℝ}
variable {b₀ : ℕ → ℝ}
open Strip.Cutoff Integrated
variable {β w : ℕ → ℝ}
variable {u : ℝ}
variable {H J τ : ℝ} {A M U V : ℕ → ℝ}

lemma combined_step (a : Trace F) (p : 2 ≤ d) (h : 0 < t) (u : -b ≤ combined F d t)
    (k : mainCost F d t ≤ e) (r : 16*b ≤ e) (w : e ≤ 1/32) (z : 0 ≤ e) :
    mainCost F d (2*t) ≤ 15/16*e := by
  have i : 0 < 2*t := by positivity
  have j : 0 < 2*(2*t) := by positivity
  have g : nextCost F d t ≤ 3/4*e^2 := rapid a p h i i k (by linarith only [w]) z
  have m := (costs_order a h d).2.1
  have v := mul_le_mul_of_nonneg_left w z
  have q : finalCost F d t ≤ 25/4*e := by
    linarith only [combined_eq a h d,k,g,m,r,v,z,u]
  have y := rapid a p h j j q (by linarith only [w]) (by positivity)
  change mainCost F d (2*t) ≤ 3/4*(25/4*e)^2 at y
  linarith only [y,v,z]

#print axioms combined_step

end YMCS.Five.Exterior.Slab.Band
