import ParityScalarVolume
/-!
# Polynomial control of the fourth moment removal cost
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible.Carry
open Torus Torus.Cells Torus.Vacuum Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open Torus.Vacuum.Slice.Continuation.Combined.Axial
open Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open YMCS.AnalyticHistory.Powers
open YMCS.Ward.Path YMCS.HighForm.Series
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
variable {M N : Shape}
open Torus.ParityClover Torus.ParityClover.Bare Torus.ParityClover.Flow
open YMCS.Curvature.Scales YMCS.Degrees Retained Real
namespace Scalar
variable {B : ℝ}

open YMCS.Conditioned

def fourth (p : Setup l τ 1) (B R : ℝ) :=
  4 * Release.factor (3*B^3) * ((3*B^3 + 2 * cap p B) * R^2) *
    (3*B^3 * YMCS.Conditioned.base Colour.Triple)^2 *
      YMCS.Curvature.Scales.price (Release.rate p) 16

lemma control {β a Q E d R : ℝ} (hb : 1 ≤ β) (b : 0 ≤ B)
    (a₀ : 0 ≤ a) (e : 0 ≤ E) (u : 0 ≤ d)
    (vol : a ≤ 3*B^3*β^3)
    (cnt : Q ≤ cap p B * β^4)
    (loss : E ≤ Release.factor (3*B^3) * (β^3 * exp (-(Release.rate p*β))))
    (leaf : d ≤ R*β) :
    4 * E * ((a + 2 * Q) * d^2) * (a * YMCS.Conditioned.base Colour.Triple)^2 ≤
      fourth p B R / β := by
  have β₀ : 0 < β := zero_lt_one.trans_le hb
  have c : 0 ≤ cap p B := by unfold cap; positivity
  have f := Release.factor_pos (by positivity : 0 ≤ 3*B^3)
  have y := zero_le_one.trans Release.unit_base
  have v : a ≤ 3*B^3*β^4 := vol.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb (by decide)) (by positivity))
  have l : (a+2*Q)*d^2 ≤ (3*B^3*β^4+2*(cap p B*β^4))*(R*β)^2 :=
    mul_le_mul (add_le_add v (mul_le_mul_of_nonneg_left cnt (by norm_num)))
      (pow_le_pow_left₀ u leaf _) (sq_nonneg _) (by positivity)
  apply (le_div_iff₀ β₀).mpr
  refine le_trans (b :=
    4 * (Release.factor (3*B^3) * (β^3 * exp (-(Release.rate p*β)))) *
      ((3*B^3*β^4+2*(cap p B*β^4))*(R*β)^2) *
      (3*B^3*β^3 * YMCS.Conditioned.base Colour.Triple)^2 * β) ?_ ?_
  · refine mul_le_mul_of_nonneg_right (mul_le_mul ?_
      (pow_le_pow_left₀ (mul_nonneg a₀ y) (mul_le_mul_of_nonneg_right vol y) _)
      (sq_nonneg _) (by positivity)) β₀.le
    exact (mul_le_mul_of_nonneg_left l (by positivity : 0 ≤ 4 * E)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left loss (by norm_num)) (by positivity))
  unfold fourth
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    (monomial (Release.rate_pos p) β₀.le 16) (by positivity))
  exact le_of_eq (by ring)

theorem removal (v : Passage r X z ρ) (b : 0 ≤ B)
    (vol : owners (v.w.step v.d) ≤ 3*B^3*v.w.β^3)
    (cnt : (Fintype.card (RootIndex l v.w.M):ℝ) ≤ 6*B^3*v.w.β^3) :
    v.fourthCharge (phaseCap (v.w.step v.d)) ≤ fourth p B (r.K*v.w.x^3) / v.w.β := by
  have leaf : v.leafCost ≤ (r.K*v.w.x^3)*v.w.β := by
    refine (r.leaf_size v.w.hz v.w.floor).trans ?_
    change r.K * (v.w.F * v.w.x^3) ≤ _
    rw [← mul_assoc,mul_right_comm]
    exact mul_le_mul_of_nonneg_left v.w.mono (mul_nonneg r.K_pos.le (pow_nonneg v.w.xp.le _))
  exact control (r.threshold_one.trans v.w.start) b (by unfold owners; positivity)
    (YMCS.Conditioned.radius_pos _ _ _) (weight_pos (r.leaf_pos v.w.hz v.w.start)).le vol
    (phase_bound v cnt) (Release.loss_bound v.w v.d vol) leaf

#print axioms control
#print axioms removal
end Scalar
end YMCS.Marked.XJ.Match.Compatible.Carry
end
