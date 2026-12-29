import ActualVertices

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)
open MeasureTheory
open YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
variable (G : RootIndex l M → HighSeries l M)
variable {P : Parameters} {C : ℝ}


def cutoff (s : Scale l m H) (C : ℝ) :=
  highRadius s / (1048576 * max 1 (supportPrice s C))

lemma cutoff_pos (C : ℝ) : 0 < cutoff s C := by
  have t := highRadius_pos s
  unfold cutoff
  positivity

structure Tuning (s : Scale l m H) (C : ℝ) (P : Parameters) : Prop where
  radius : P.r = highRadius s
  price : supportPrice s C ≤ P.C
  slack : P.t < P.u

lemma tune {t : ℝ} (a : 0 < t) (b : t < cutoff s C) :
    ∃ P, Tuning s C P ∧ P.t = t ∧ P.δ = cutoff s C ∧ P.u = cutoff s C := by
  let K := max 1 (supportPrice s C)
  have p : 0 < K := lt_max_of_lt_left zero_lt_one
  have r := highRadius_pos s
  have e : K * cutoff s C / highRadius s = 1/1048576 := by
    change K * (highRadius s / (1048576 * K)) / highRadius s = _
    field_simp
  let P : Parameters := ⟨t,highRadius s,cutoff s C,cutoff s C,K,a,r,b.le,b.le,
    le_max_left _ _,e.le,e.le.trans (by norm_num)⟩
  exact ⟨P,⟨rfl,le_max_right _ _,b⟩,rfl,rfl,rfl⟩

lemma clip_size (a : Tuning s C P) : P.δ ≤ scaleHigh s := by
  have p := P.tp.trans_le P.td
  have e := (div_le_iff₀ P.rp).mp P.ball
  have t := le_mul_of_one_le_left p.le P.hc
  have w : P.r ≤ scaleHigh s := by
    rw [a.radius,highRadius]
    exact div_le_self (positive_high s).le (Real.one_le_exp (by norm_num))
  linarith [P.rp]

theorem vertex_row [LinearOrder (Free l M)] (b : Anchored s C G)
    (a : Tuning s C P) : YMCS.CountableRows.Row (vertices s G) P := by
  intro F x
  refine le_trans ?_ ((support_row s b F x).trans a.price)
  have e : (F.filter fun d => x ∈ (vertices s G).S d) = (F.filter fun d => x ∈ supportAt d.val.2) := by
    ext; simp [vertices]
  simp only [vertices] at e ⊢
  try rw [e]
  apply sum_le_sum
  intro d _
  have p : 0 ≤ chargeAt s G d := mul_nonneg (Real.exp_pos _).le
    (mul_nonneg (norm_nonneg _) (pow_nonneg (highRadius_pos s).le _))
  have h := le_mul_of_one_le_left p (Real.one_le_exp
    (mul_nonneg (rate_pos s).le (show 0 ≤ width d.val.2 from Metric.diam_nonneg)))
  rw [Input.charge,a.radius]
  exact h


end
end YMCS.Torus.Vacuum.Slice
