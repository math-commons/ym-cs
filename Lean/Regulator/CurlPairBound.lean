import CurlRealFactor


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

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)


namespace Smoothing

namespace MatrixData

open YMCS.AnalyticHistory.Powers
namespace Frequency

open Schur.Window YMCS.FourierMinimum Axial
variable (x : Site (fine l M)) (y : Site M) (i j a k b : Axis)
    (p : Mode (fine l M)) (q : Mode M)
variable (o₁ : Schur.Orbit τ (fine l M) β C) (hl : 2 ≤ l.val) (ht : 0 < τ)

lemma k_pair {N : Shape} (u : Mode N) :
    ‖Schur.k u i‖ * ‖Schur.k u a‖ ≤ Schur.momentumSq u := by
  have h (t) : ‖Schur.k u t‖^2 ≤ Schur.momentumSq u := by
    rw [← Complex.normSq_eq_norm_sq]
    exact single_le_sum (f := fun a => Complex.normSq (Schur.k u a))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ t)
  nlinarith only [h i,h a,sq_nonneg (‖Schur.k u i‖-‖Schur.k u a‖)]

lemma fold_diff :
    ‖Schur.k (foldMode l M p) a‖ ≤ l.val * ‖Schur.k p a‖ := by
  rw [Schur.ratio]
  exact mul_le_of_le_one_left (by positivity) (Schur.digit_unit _ _ _)

include o₁ ht in
lemma cancel_pair :
    ‖Schur.k p i‖ * ‖(C p j:ℂ)‖ * ‖Schur.k (foldMode l M p) a‖ ≤
      Schur.topCost τ * l.val := by
  have t := Schur.top_pos ht
  by_cases h : p = 0
  · subst p
    simpa [Schur.zero_k] using (show (0:ℝ) ≤ Schur.topCost τ * l.val by positivity)
  have c := (Schur.history (o₁.history ht)).2.1 p j
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos c]
  refine (mul_le_mul_of_nonneg_left (fold_diff a p) (by positivity)).trans ?_
  rw [show ‖Schur.k p i‖ * C p j * (l.val * ‖Schur.k p a‖) =
    C p j * (‖Schur.k p i‖ * ‖Schur.k p a‖) * l.val by ring]
  exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left (k_pair i a p) c.le).trans
    (o₁.sandwich ht h j).2) (by positivity)

def constant (τ : ℝ) := Schur.topCost τ * IntervalSymbol.A * Schur.ceilMetric τ

lemma constant_pos (ht : 0 < τ) : 0 < constant τ := by
  have t := Schur.top_pos ht
  have w := Schur.ceil_pos ht
  unfold constant IntervalSymbol.A
  positivity

include o₁ ht hl in
lemma leg_cost :
    ‖legWeight l τ C p i j a‖ ≤ constant τ * Aliases.W (label l M p)^2 := by
  have h := constant_pos ht
  by_cases u : foldMode l M p = 0
  · simp [legWeight,u,Schur.zero_k]
    positivity
  obtain ⟨f,g⟩ := (Schur.Orbit.advance o₁ hl).metric ht u a j
  have t := (Schur.floor_pos ht).trans_le f
  have z := Schur.top_pos ht
  have e : ‖Cells.symbol l M p j‖ ≤
      IntervalSymbol.A * Aliases.W (label l M p)^2 / l.val := by
    rw [actual_symbol]
    exact IntervalSymbol.symbol_le _ _ _ (all_charts l M p)
  simp only [legWeight,norm_mul,RCLike.norm_conj,Complex.norm_real,Real.norm_eq_abs,abs_of_pos t]
  have w := mul_le_mul (mul_le_mul (cancel_pair i j a p o₁ ht) e (norm_nonneg _) (by positivity))
    g t.le (by unfold IntervalSymbol.A; positivity)
  unfold constant
  rw [Complex.norm_real,Real.norm_eq_abs] at w
  exact le_trans (le_of_eq (by ring)) (w.trans_eq (by field_simp))

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
