import RescaledEnergy

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {D₀ : ℝ} (P : Background l M)

variable (L : Lift l M) (s : 0 < ρ) (e : ρ ≤ 1)


def adjusted (ρ : ℝ) : Background l M where
  low x := energyAt ρ (P.low x)
  quad x := energyAt ρ (P.quad x)
  rest x := energyAt ρ (P.rest x)
  force := rescaled ρ P.force
  angled i := L i + AnalyticHistory.residual ρ (P.angled i)
  coefficient := P.coefficient

structure Reference (D : ℝ) (h : 0 < r) (R D₀ δ : ℝ) : Prop where
  positive : 1 ≤ R
  low : pays h.le R P.low
  quad : ∀ x, cost (w loc h.le {Slice.corner l M x}) (P.quad x) ≤ R
  quadratic : ∀ x, fromDegree 2 (P.quad x) = P.quad x
  rest : jointPays h.le R P.rest
  cubic : ∀ x, fromDegree 3 (P.rest x) = P.rest x
  force : Rows loc (marks l M) h.le (1/8) P.force
  nonlinear : ∀ i, fromDegree 2 (P.force i) = P.force i
  linear : accepts h.le (δ/2) L
  angles : accepts h.le R P.angled
  bound : 0 < δ ∧ δ ≤ 1 ∧ loss l r δ ≤ 1/4
  multiplier : factor l r P.coefficient D ≤ D₀

lemma half_bound (l : ℕ+) (M : Shape) :
    Rows (rawMark l M) (rawMark l M) hr (1/2) (half M) :=
  inputs hr (by norm_num) le_rfl

include s e in
lemma half_dilate (i : AngleSlot M) :
    dilate ρ (half M i) = ρ • half M i := by
  apply Degrees.same
  intro m
  rw [dilate,twist_entry (fun n => fit_power n s.le e),AbsoluteSeries.scale,Complex.real_smul,
    half,extRows,letter,readAtom]
  split
  · rename_i c
    subst m
    simp [deg,slots,Finset.card_sigma,Finsupp.support_single]
  simp

end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
