import CurlRealBound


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
variable (F : Axis → Axis → Mode M → ℂ) (o : Site M)
variable {s₀ B₀ : ℝ} (p₀ : 0 < s₀) (q₀ : s₀ ≤ 1) (v₀ : 0 ≤ B₀)

def inverseWave (G : Mode M → ℂ) : Angle M :=
  ∑ p : Mode M, (Cells.wave p).field (fun _ => G p / Fintype.card (Site M))

lemma inverse_at (G : Mode M → ℂ) :
    inverseWave G y i = rowCoef (-y) G := by
  simp only [inverseWave,Finset.sum_apply,rowCoef,neg_neg]
  change ∑ p, p y * (G p / (Fintype.card (Site M):ℂ)) = _
  simp only [← mul_div_assoc,← sum_div]

lemma inverse_coeff (G : Mode M → ℂ) :
    coeff (inverseWave G) q i = G q / Fintype.card (Site M) := by
  simp [inverseWave,coeff_sum,coeff_wave]

lemma square_sum (G : Mode M → ℂ) :
    (∑ y, ‖rowCoef (y-o) G‖^2) = ∑ q, ‖G q‖^2 / Fintype.card (Site M) := by
  have eq : (∑ y, ‖rowCoef (y-o) G‖^2) = ∑ y, ‖inverseWave G y 0‖^2 := by
    refine Fintype.sum_equiv ((Equiv.subRight o).trans (Equiv.neg _)) _ _ fun y => ?_
    simp [inverse_at]
  rw [eq]
  apply Complex.ofReal_injective
  simp only [← Complex.normSq_eq_norm_sq,Complex.ofReal_sum,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.normSq_eq_conj_mul_self]
  rw [expand_norm]
  refine sum_congr rfl fun q _ => ?_
  rw [inverse_coeff,map_div₀,map_natCast]
  have g := nzVolume M
  field_simp

lemma single_square (G : Mode M → ℂ) (h : ∀ q, ‖G q‖ ≤ B₀) :
    ∑ y, (rowCoef (y-o) G).re^2 ≤ B₀^2 := by
  have e (z : ℂ) : z.re^2 ≤ ‖z‖^2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 2
  refine (sum_le_sum (fun y _ => e (rowCoef (y-o) G))).trans ?_
  rw [square_sum]
  refine (sum_le_sum (s := univ) (fun q _ =>
    div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (h q) 2)
      (Nat.cast_nonneg (Fintype.card (Site M))))).trans_eq ?_
  rw [sum_const,card_univ,nsmul_eq_mul]
  have a : Fintype.card (Mode M) = Fintype.card (Site M) := by simp [Mode]
  rw [a,mul_div_cancel₀ _ (by positivity)]

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
