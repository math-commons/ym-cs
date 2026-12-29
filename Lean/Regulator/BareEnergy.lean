import BareDet
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
open Colour Real Comparison
variable {M N : Shape} {F : Field M → ℝ} {B r C c d u D t : ℝ}
variable {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}
open Prediction Cells Schur.Estimate LatticePaths
variable {l : ℕ+} {s ρ τ : ℝ} {k : ℤ} {n : ℕ}
variable {I J : Laws (fine l M)}
variable {H K γ : ℝ} {M' N' : Shape} {W' : Laws N'} {X' Y' : Laws M'}

open scoped Matrix.Norms.L2Operator
open WilsonFree
namespace WilsonBall
variable {ι : Type} [Fintype ι] [DecidableEq ι] {β : ℝ}


lemma face_price (p : 0 < β) {U : Field M} (w : ∀ e, defect (U e) ≤ β⁻¹)
    (x : Site M) (i j : Axis) : β * defect (face U x i j) ≤ 16 := by
  have v (e) : op.d (U e) ((1:Field M) e) ≤ √(2*β⁻¹) :=
    Real.le_sqrt_of_sq_le ((wilson_norm _).trans_le
      (mul_le_mul_of_nonneg_left (w e) (by norm_num)))
  have h := face_change v x i j
  have z : face (1:Field M) x i j = 1 := by simp [face]
  rw [z,op.zero,zero_add] at h
  have a := pow_le_pow_left₀ (Squares.d_pos ..) h 2
  rw [show op.d (face U x i j) 1 ^ 2 = 2 * defect (face U x i j) from wilson_norm _,
    mul_pow,sq_sqrt (by positivity)] at a
  rw [mul_comm,← le_div_iff₀ p,div_eq_mul_inv]
  linarith

lemma energy_price (p : 0 < β) {U : Field M} (w : ∀ e, defect (U e) ≤ β⁻¹) :
    β * energy U ≤ 48 * count M := by
  change β * (∑ x, ∑ i : Axis, defect (face U x (i+1) (i+2))) ≤ _
  rw [mul_sum]
  calc
    _ ≤ ∑ _x : Site M, ∑ _i : Axis, (16:ℝ) := by
      refine sum_le_sum fun x _ => ?_
      rw [mul_sum]
      exact sum_le_sum fun _ _ => face_price p w _ _ _
    _ = _ := by simp [count,Axis]; ring

lemma gauge_one (M : Shape) (β : ℝ) : gauge β (1:Field M) = 1 := by
  have e : energy (1:Field M) = 0 := by simp [energy,face]
  rw [gauge,e,mul_zero,neg_zero,Real.exp_zero]

lemma gauge_outer (p : 0 < β) (j : t ≤ 1) (U : Field M) :
    gauge β U ≤ gauge (t*β) U := by
  rw [gauge,gauge,Real.exp_le_exp,neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left p.le j) (energy_nonneg _)

lemma pure_ball (p : 0 < β) (j : t ≤ 1) (h : 48 ≤ C) :
    LinkBall (gauge (N := M) β) β C t := by
  constructor
  · intro U w
    rw [gauge_one,one_mul,gauge,Real.exp_le_exp,neg_le_neg_iff]
    exact (energy_price p w).trans (mul_le_mul_of_nonneg_right h (count_pos M).le)
  intro U _
  rw [gauge_one,one_mul]
  refine (gauge_outer p j U).trans (le_mul_of_one_le_left (gauge_pos _ _).le
    (Real.one_le_exp (mul_nonneg (by linarith) (count_pos _).le)))

end WilsonBall

end
end YMCS.Torus.Vacuum.Forest
