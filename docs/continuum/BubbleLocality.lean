import VertexBounds
/-!
# The two localized insertions in the Wilson bubble
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Torus.ParityClover.Grid.Cube
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier
variable {m : ℕ+}
open YMCS.Curvature.Block.Wilson
open YMCS.Curvature.Block
open YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open ScoreRows.Propagation.VacuumDensity.Mixed
open YMCS.Torus.WilsonLoop.Marked.Ball.Slot.PairSum renaming gap → sep
open YMCS.CloverTail

open Real (exp)
variable {r K : ℝ}
lemma patch_sum (x : Point m) (i : Axis) {f : Torus.State (cube m) → ℂ} {M : ℝ}
    (h : ∀ a, a ∉ patch x i → f a = 0)
    (b : ∀ a ∈ patch x i, ‖f a‖ ≤ M) (p : 0 ≤ M) :
    ‖∑ a, f a‖ ≤ 8 * M := by
  rw [← sum_subset (subset_univ (patch x i)) (fun a _ => h a)]
  refine (norm_sum_le _ _).trans ((sum_le_sum b).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast patch_size x i) p

def segment (x : Point m) (i c : Axis) :=
  (Wilson.free (cube m))⁻¹ * Wilson.vertex (cube m) (pin x i c)

lemma segment_zero (x : Point m) (i c : Axis) (a b : Torus.State (cube m))
    (h : b ∉ patch x i) : segment x i c a b = 0 := by
  rw [segment,Matrix.mul_apply]
  exact sum_eq_zero (fun l _ => by rw [vertex_support x i c l b (fun t => h t.2),mul_zero])

def segmentCost (r K : ℝ) := 8 * (K * exp (2*r) * vertexCost)
lemma segment_pos (r : ℝ) (k : 0 < K) : 0 < segmentCost r K := by
  have := vertex_pos
  unfold segmentCost
  positivity

theorem segment_bound (hr : 0 < r) (hk : 0 < K) (d : InverseDecay r K)
    (x y : Point m) (i c j : Axis) (a b : Torus.State (cube m)) (ha : a ∈ patch y j) :
    ‖segment x i c a b‖ ≤ segmentCost r K * exp (-r * sep x y) := by
  rw [segment,Matrix.mul_apply,segmentCost,mul_assoc 8]
  have v := vertex_pos
  refine patch_sum x i (fun l h => ?_) (fun l hl => ?_) (by positivity)
  · rw [vertex_support x i c l b (fun t => h t.1),mul_zero]
  have t : sep x y ≤ 2 + sep a.1 l.1 := by
    linarith [Spatial.tri x l.1 y,Spatial.tri l.1 a.1 y,Spatial.symm l.1 a.1,
      Spatial.symm a.1 y,patch_near y j a ha,patch_near x i l hl]
  have e : exp (-r * sep a.1 l.1) ≤ exp (2*r) * exp (-r * sep x y) := by
    rw [← Real.exp_add,Real.exp_le_exp]
    nlinarith [mul_le_mul_of_nonneg_left t hr.le]
  have w : ‖((Wilson.free (cube m))⁻¹) a l‖ ≤ K * exp (-r * sep a.1 l.1) := d _ a l
  rw [norm_mul]
  refine (mul_le_mul (w.trans (mul_le_mul_of_nonneg_left e hk.le)) (vertex_bound x i c l b)
    (norm_nonneg _) (by positivity)).trans_eq ?_
  ring

#print axioms segment_bound

end YMCS.Torus.ParityClover.Grid.Cube
end
