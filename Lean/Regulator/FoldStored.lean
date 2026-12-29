import FoldRate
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

open YMCS.AnalyticHistory
variable {B : ℝ} {F : YMCS.AnalyticHistory.Family M} {d : 0 < μ}
  (c : Room ρ b r) (p : 0 < B) (h : b ≤ 1) (k : 0 ≤ C)

def amplitude (C r ρ : ℝ) := C/r^2 + C*(2/ρ)^2
def surcharge (C r ρ μ : ℝ) (M : Shape) (R : ℕ) :=
  count M * (weights (amplitude C r ρ) μ R*r^2)
def responseCost (C r ρ μ : ℝ) := energyPrice (amplitude C r ρ) μ

lemma amp_nn (k : 0 ≤ C) (r ρ : ℝ) : 0 ≤ amplitude C r ρ := by
  unfold amplitude; positivity

lemma price_nn (k : 0 ≤ C) (r ρ : ℝ) (d : 0 < μ) : 0 ≤ responseCost C r ρ μ := by
  have m := finite_cost (amp_nn k r ρ) d 0
  simpa [loading,responseCost] using m

lemma residual_nn (k : 0 ≤ C) (r ρ μ : ℝ) (M : Shape) (R : ℕ) :
    0 ≤ surcharge C r ρ μ M R := by
  have g := weights_nn (amp_nn k r ρ) μ R
  unfold surcharge count
  positivity

include c p h k

theorem row_energy (a : RealStored d ρ (C/B) F) (m : Small r U) (u : roomier M R) :
    B * ‖sumAt F (logAngles ρ U)‖ ≤ responseCost C r ρ μ * energy U + surcharge C r ρ μ M R := by
  let G := amplitude C r ρ
  have g := amp_nn k r ρ
  have y : C ≤ G*r^2 := by
    have z := c.width
    rw [← div_le_iff₀ (by positivity : 0 < r^2)]
    exact le_add_of_nonneg_right (by positivity)
  have e : C*(2/ρ)^2 ≤ G := le_add_of_nonneg_left (by positivity)
  change B * ‖∑ x, atRow ρ (F x) U‖ ≤ _
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) p.le).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun x _ => anchored_estimate (x := x) c d g
    (a.1.2.2 x) (a.1.2.1 x) p (a.1.1 x) y e h m u).trans ?_
  rw [sum_add_distrib,sum_comm,sum_const,card_univ,nsmul_eq_mul]
  simp_rw [term_sum]
  rw [← sum_mul]
  exact add_le_add_left (mul_le_mul_of_nonneg_right (finite_cost g d R) (energy_nonneg U)) _

theorem centered_patch {Y : Laws M} (a : RealStored d ρ (C/B) F)
    (read : ∀ v, ‖v‖ ≤ b → Y.loss (expPoint (2*ρ) v) - Y.loss 1 = (sumAt F v).re)
    (m : Small r U) (u : roomier M R) :
    |B*(Y.loss U - Y.loss 1)| ≤
      responseCost C r ρ μ * energy U + surcharge C r ρ μ M R := by
  have s := read _ (c.field (small_mono m (by linarith only [c.width]))).1
  rw [← (c.field (small_mono m (by linarith only [c.width]))).2] at s
  rw [s,abs_mul,abs_of_pos p]
  exact (mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) p.le).trans
    (row_energy c p h k a m u)

end
end YMCS.Torus.Vacuum.Forest.Fold
