import MirrorInverse
/-!
# A square-root coupling scale for the test region, independent of the volume
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.FiveBox.SiteCut
open Torus
variable {N : Shape} {i : Axis}

open LocalDet Near Vacuum.Forest
namespace Mirror
variable {β x y : ℝ} {P Q : Field N → ℂ} {k : ℤ}

open Vacuum.Comparison
open scoped Matrix.Norms.L2Operator

def width (β : ℝ) := 240 * Real.sqrt β

lemma width_ge (h : 1 ≤ β) : 240 ≤ width β := by
  have e := Real.sqrt_le_sqrt h
  rw [Real.sqrt_one] at e
  unfold width
  linarith

lemma width_pos (h : 1 ≤ β) : 0 < width β := by linarith [width_ge h]

lemma good {U : Field N} (b : 1 ≤ β) (a : Near.Close (width β) U) : Cap (1/30) U := by
  have t : (width β)⁻¹ ≤ (240:ℝ)⁻¹ :=
    inv_anti₀ (by norm_num) (width_ge b)
  have p := pow_le_pow_left₀ (inv_nonneg.mpr (width_pos b).le) t 2
  refine ⟨by norm_num,fun x i j => ?_⟩
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by norm_num)
  rw [wilson_norm]
  change 2 * Vacuum.defect _ ≤ _
  linarith only [face_price U x i j,a (x,i),a (Torus.step x i,j),a (Torus.step x j,i),a (x,j),p]

lemma action_le {U : Field N} (b : 1 ≤ β) (a : Near.Close (width β) U) :
    exp (-(3 * BulkFree.volume N)) ≤ Torus.gauge β U := by
  have u := zero_lt_one.trans_le b
  have t : β * (32 * ((width β)⁻¹)^2) ≤ 1 := by
    rw [inv_pow,← mul_assoc,← div_eq_mul_inv,div_le_iff₀ (pow_pos (width_pos b) _),
      width,mul_pow,Real.sq_sqrt u.le]
    linarith
  rw [Torus.gauge,Real.exp_le_exp,neg_le_neg_iff]
  refine (mul_le_mul_of_nonneg_left (Near.action a) u.le).trans ?_
  rw [mul_left_comm]
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) (BulkFree.volume_nn N)) t

lemma mask_hi (u : ℝ) (U : Field N) : mask u U ≤ 1 :=
  prod_le_one (fun _ _ => taper_lo _ _) (fun _ _ => taper_hi _ _)

#print axioms width_ge
#print axioms good
#print axioms action_le
#print axioms mask_hi

end Mirror

end YMCS.Marked.FiniteLevel.FiveBox.SiteCut
