import AxialLayers
open Matrix Filter Finset
open scoped Matrix.Norms.L2Operator Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison YMCS.LatticePaths
noncomputable section
variable {M : Shape} {K R : ℕ} {U V : Field M} {δ r ε : ℝ}
namespace Fold
variable {w : ℕ → ℝ} {x : Site M} {f : Field M → ℂ}

lemma partial_sum (h : ∀ j, 0 ≤ w j) (a : K ≤ R) :
    (∑ j ∈ range K, term w U x j) ≤ ∑ j ∈ range R, term w U x j :=
  sum_le_sum_of_subset_of_nonneg (range_mono a) (fun i _ _ => mul_nonneg (h i) (sq_nonneg _))

theorem Layers.point (e : Layers f x r R w) (p : 0 < r)
    (m : Small r U) (u : roomier M R) (h : ∀ j, 0 ≤ w j) :
    ‖f U‖ ≤ (∑ j ∈ range R, term w U x j) + w R*r^2 := by
  obtain ⟨K,k,b,d⟩ := largest U x p R
  let V := rotate (center U x K) U
  have a : roomier M K := fun i => by have := u i; omega
  have j : Small (3*r) V := small_mono (wide p m a (Real.sqrt_nonneg _) (cost_near U x _))
    (by unfold radius at b; linarith only [b])
  have l (i : ℕ) (z : i ∈ range K) : ‖e.part i V‖ ≤ term w U x i := by
    have n := mem_range.mp z
    exact e.local_sq i (lt_of_lt_of_le n k) V j _ (radius_nn _ _ _)
      (fun y y₀ i => nested i y₀ a n (Real.sqrt_nonneg _) (cost_near U x _))
  rw [e.invariant (center U x K) U m j]
  refine (sub_le_iff_le_add.mp (norm_sub_norm_le (f V) (∑ i ∈ range K, e.part i V))).trans
    ((add_le_add (e.tail K k V j) ((norm_sum_le _ _).trans (sum_le_sum l))).trans ?_)
  rw [add_comm]
  by_cases t : K = R
  · rw [t]
  have d := d.resolve_left t
  have v : K+1 ≤ R := by omega
  have q := partial_sum (U := U) (x := x) h v
  rw [sum_range_succ] at q
  exact le_add_of_le_of_nonneg ((add_le_add_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ p.le d.le 2) (h K)) _).trans q)
      (mul_nonneg (h _) (sq_nonneg _))
end Fold

end
end YMCS.Torus.Vacuum.Forest
