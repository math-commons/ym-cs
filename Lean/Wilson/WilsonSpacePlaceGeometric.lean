import WilsonSpacePlaceLoss
/-!
# A spatial average detects every frequency above its inverse length
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset UniformSpace
open scoped Classical Topology ComplexConjugate ComplexOrder InnerProductSpace
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
open YMCS.Marked


variable {G : Type} [AddCommGroup G] [Fintype G]
    {K : G → ℂ} (a : LinkRP.formPositive (fun x y => K (x-y)))


lemma phase_sum (χ : AddChar G ℂ) (e : G) (m : ℕ) :
    ‖∑ i ∈ range m, χ (i • e)‖ * phase χ e ≤ 2 := by
  rw [phase,← norm_mul]
  simp_rw [χ.map_nsmul_eq_pow]
  rw [geom_sum_mul,← χ.map_nsmul_eq_pow]
  exact phase_bound _ _

lemma distant_phase (χ : AddChar G ℂ) (e : G) {m : ℕ}
    (h : 4 ≤ m * phase χ e) :
    (m:ℝ)/2 ≤ ∑ i ∈ range m, (1-(χ (i • e)).re) := by
  have hp : 0 < phase χ e := pos_of_mul_pos_right (lt_of_lt_of_le (by norm_num) h)
    (Nat.cast_nonneg _)
  have z : ‖∑ i ∈ range m, χ (i • e)‖ ≤ (m:ℝ)/2 :=
    le_of_mul_le_mul_right ((phase_sum χ e m).trans (by linarith only [h])) hp
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one,← Complex.re_sum]
  linarith only [(Complex.re_le_norm _).trans z]

include a

theorem tail_price (e : G) {m : ℕ} {L R : ℝ} (l : 0 < L) (u : 4*L ≤ m*R) :
    (m:ℝ)/2 * tail K e L R ≤ ∑ i ∈ range m, loss K (i • e) := by
  simp_rw [loss_modes a]
  rw [tail,mul_sum,sum_comm (s:=range m)]
  apply sum_le_sum
  intro χ _
  rw [← sum_mul]
  have z := (mode_positive a χ).1
  split
  · rename_i h
    have p : 4 ≤ m * phase χ e := by
      apply le_of_mul_le_mul_right _ l
      exact u.trans ((mul_le_mul_of_nonneg_left h.le (Nat.cast_nonneg m)).trans_eq (by ring))
    exact mul_le_mul_of_nonneg_right (distant_phase χ e p) z
  rw [mul_zero]
  exact mul_nonneg (sum_nonneg (fun _ _ => (phase_cost _ _).1)) z

#print axioms phase_sum
#print axioms distant_phase
#print axioms tail_price
end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction
