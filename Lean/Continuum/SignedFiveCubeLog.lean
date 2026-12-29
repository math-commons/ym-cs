import SignedFiveIntegralResult
/-! A two-cube entropy bound controls the full spatial square by separate convexity. -/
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

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
variable {D : Five.Box}

def cubeCost (D : Five.Box) := 8 * D 1 1 1 - D 2 2 2

lemma triple_heat (w : Five.Trace D) (a : 0 < x) (b : 0 < y) :
    D 3 x y ≤ 3 * D 1 x y := by
  obtain ⟨X,c⟩ := w.lists a b
  have e : HasSum X (Real.exp (D 1 x y)) := by simpa using c.2.2 1 one_pos
  have d := c.2.2 (↑(3:ℕ)) (by norm_num)
  simp only [Real.rpow_natCast] at d
  norm_num only [Nat.cast_ofNat] at d
  have q (i : ℕ) : X i ^ 3 ≤ X i * Real.exp (D 1 x y) ^ 2 := by
    rw [pow_succ']
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (c.1 i) (le_hasSum e i fun j _ => c.1 j) 2) (c.1 i)
  have r := hasSum_le q d (e.mul_right (Real.exp (D 1 x y) ^ 2))
  rw [← pow_succ',← Real.exp_nat_mul] at r
  simpa using Real.exp_le_exp.mp r

def cubePlane (D : Five.Box) : Five.Plane := ⟨0,0,0,D 1 1 1⟩

theorem cube_corners (w : Five.Trace D) :
    Five.Corners (Five.residual D (cubePlane D)) 0 := by
  have h : (0:ℝ) < 3 := by norm_num
  have a := triple_heat w one_pos one_pos
  have b := triple_heat w h one_pos
  have c := triple_heat w h h
  unfold Five.Corners Five.residual cubePlane Five.Plane.eval
  simp only [zero_mul,zero_add]
  refine ⟨by linarith,?_,?_,?_⟩ <;> linarith only [a,b,c,
    w.turn one_pos one_pos h,w.turn h one_pos one_pos,w.turn one_pos h h,w.turn h one_pos h]

end YMCS.Marked.Shell.LocalPhase
end
