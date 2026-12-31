import BubbleLocality
import GreenRange
/-!
# Uniform locality of the actual two-link response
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

def bubbleCost (r K : ℝ) := 8 * (8 * (segmentCost r K)^2)
lemma bubble_pos (r : ℝ) (k : 0 < K) : 0 < bubbleCost r K := by
  have := segment_pos r k
  unfold bubbleCost
  positivity

theorem trace_bound (hr : 0 < r) (hk : 0 < K) (d : InverseDecay r K)
    (x y : Point m) (i c j t : Axis) :
    ‖(segment x i c * segment y j t).trace‖ ≤ bubbleCost r K * exp (-r * sep x y) := by
  have s := segment_pos r hk
  have e : exp (-r * sep y x) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
      (Spatial.nonneg _ _))
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply]
  rw [bubbleCost,mul_assoc 8,mul_assoc 8]
  refine patch_sum y j (fun a ha => ?_) (fun a ha => ?_) (by positivity)
  · refine sum_eq_zero (fun b _ => ?_)
    rw [segment_zero y j t b a ha,mul_zero]
  refine patch_sum x i (fun b hb => ?_) (fun b hb => ?_) (by positivity)
  · rw [segment_zero x i c a b hb,zero_mul]
  rw [norm_mul]
  have q := (segment_bound hr hk d y x j t i b a hb).trans
    ((mul_le_mul_of_nonneg_left e s.le).trans_eq (mul_one _))
  refine (mul_le_mul (segment_bound hr hk d x y i c j a b ha) q (norm_nonneg _)
    (by positivity)).trans_eq ?_
  ring

lemma hess_exp (hr : 0 < r) (hk : 0 < K) (d : InverseDecay r K)
    (x : Point m) (i c j t : Axis) :
    |hess i c j t x| ≤ bubbleCost r K * exp (-r * rad x) := by
  rw [hess,bil,Wilson.bubble,abs_div,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<2)]
  have b := trace_bound hr hk d x 0 i c j t
  rw [Spatial.symm x 0] at b
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans ((Complex.abs_im_le_norm _).trans b)

def Moments4 (D : ℝ) :=
  ∀ (m : ℕ+) (a c b t : Axis), ∑ z : Point m, |hess a c b t z| * (1+rad z)^4 ≤ D

theorem hess_moment : ∃ D : ℝ, 0 < D ∧ Moments4 D := by
  obtain ⟨r,K,hr,hk,d⟩ := inverse_decay
  have h := bubble_pos r hk
  have u := Spatial.envelope_pos hr
  have v := Spatial.lattice_pos (half_pos hr)
  refine ⟨bubbleCost r K * Spatial.envelope r * Spatial.lattice (r/2), by positivity, ?_⟩
  intro n a c b t
  have w : (∑ z : Point n, exp (-(r/2)*rad z)) ≤ Spatial.lattice (r/2) := by
    simpa only [rad,div_one,one_pow,mul_one] using
      Spatial.exp_sum (0:Point n) (s:=1) le_rfl (half_pos hr)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left w (mul_nonneg h.le u.le))
  rw [Finset.mul_sum]
  apply sum_le_sum
  intro z _
  have q := rad_pos z
  refine (mul_le_mul_of_nonneg_right (hess_exp hr hk d z a c b t) (by positivity)).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left (Spatial.polynomial hr q) h.le

#print axioms trace_bound
#print axioms hess_moment

end YMCS.Torus.ParityClover.Grid.Cube
end
