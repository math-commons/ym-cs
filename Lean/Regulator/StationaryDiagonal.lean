import ColourLog
import RegulatorSequence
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

def logEntry (T : Fields M) (Z : SeriesMat l M) (Λ : ℝ) (i : Slot l M) :=
  subst (logMat Λ Z i i) (front T)

def halfLog (T : Fields M) (Z : SeriesMat l M) (Λ : ℝ) (j : Free l M) :=
  (1/2:ℝ) • ∑ a : Axis, logEntry T Z Λ (j,a)

def stationaryLog (T : Fields M) (Z : SeriesMat l M) (Λ : ℝ) (y : Site M) :=
  ∑ j : Free l M with TwoFields.cellOf j = y, halfLog T Z Λ j

include sp in
lemma log_diagonal : Rows loc (rawMark l M) hr (diskCost C₀ q₀ * q₀)
    (fun i => logMat Λ Z i i) := by
  intro i
  have g := KernelRows.atEntry sp.log i i
  simp [geo,SpatialCost.actual,cost,SpatialCost.positions,w] at g ⊢
  exact g

include cut small sp in
lemma diagonal_cost :
    cost (w (fineMark M) hr {locate (TwoFields.cellOf i.1)})
      (logEntry T Z Λ i) ≤ Real.exp (r*3) * (diskCost C₀ q₀ * q₀) := by
  rw [same_cost hr l]
  have b := packed_shift hr cut small (log_diagonal hr B sp) i
  have y : dist (Slice.corner l M (TwoFields.cellOf i.1)) (loc i) ≤ 3 :=
    pin_bound (l := l) (M := M) i.1.val.1
  refine (moveCost (rawMark l M) hr _ (loc i) _).trans ?_
  exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left y hr)) b
    (SpatialCost.nonneg _ _) (Real.exp_pos _).le

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
