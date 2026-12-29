import StationaryDiagonal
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

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}

open YMCS.SpectralRows
variable (g₁ : Frames M) (j₁ : Free l M)
  (Z₁ Z₂ : Matrix (Slot l M) (Slot l M) ℂ)
variable {Z : SeriesMat l M} {C₀ q₀ : ℝ}
  (v₁ v₂ : Value (AngleSlot M →₀ ℕ))
  (a : 0 ≤ C₀) (q₁ : 0 ≤ q₀)
  (sp : Spectral B t m Λ C₀ q₀ hr Z)
open Conversion YMCS.Ward
variable (T : Fields M) (cut : Rows (fineMark M) (fineMark M) hr c T)
  (small : c ≤ 1) (ang : ConversionAt Angular.test (t/2) T)

def logAllowance (l : ℕ+) (r C q : ℝ) :=
  3 * (l.val:ℝ)^3 * (1/2 * (3 * (Real.exp (r*3) * (diskCost C q * q))))

include sp cut small in
lemma triple_cost :
    cost (w (fineMark M) hr {locate (TwoFields.cellOf j₁)}) (halfLog T Z Λ j₁) ≤
      1/2 * (3 * (Real.exp (r*3) * (diskCost C₀ q₀ * q₀))) := by
  rw [halfLog,scaleCost,abs_of_pos (by norm_num : (0:ℝ)<1/2)]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sumCost _ _ _).trans ?_
  have f := sum_le_sum (s := univ) (fun a _ => diagonal_cost hr B (j₁,a) sp T cut small)
  simpa [Axis,Finset.sum_const] using f

include sp cut small a q₁ in
theorem log_price :
    AnalyticHistory.fits h (stationaryLog T Z Λ) (logAllowance l r C₀ q₀) := by
  intro y
  let U := univ.filter (fun j : Free l M => TwoFields.cellOf j = y)
  let p := 1/2 * (3 * (Real.exp (r*3) * (diskCost C₀ q₀ * q₀)))
  have f (j) (hj : j ∈ U) :
      cost (w (fineMark M) hr {locate y}) (halfLog T Z Λ j) ≤ p := by
    rw [← (mem_filter.mp hj).2]
    exact triple_cost hr B j sp T cut small
  change cost (w (fineMark M) hr {locate y}) (∑ j ∈ U, halfLog T Z Λ j) ≤ _
  refine (sumCost _ _ _).trans ((sum_le_sum f).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  by_cases h : U.Nonempty
  · obtain ⟨j,w⟩ := h
    have p₀ := (SpatialCost.nonneg _ _).trans (f j w)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast TwoFields.cell_size (l := l) y) p₀
  · rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,zero_mul]
    have y₀ := sub_pos.mpr sp.upper
    unfold logAllowance diskCost
    positivity

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
