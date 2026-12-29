import CurlIncidence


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

lemma contribution (G : Mode M → ℂ) :
    ∑ z : Site M, (rowCoef (z-o) G).re * incidence (((z,i),k),j) ((y,a),k) =
      (rowCoef (y-o) fun q => G q * wedge (Schur.k q) (Schur.Window.unit a) i j).re := by
  have e : ∑ z : Site M, rowCoef (z-o) G * incidence (((z,i),k),j) ((y,a),k) =
      rowCoef (y-o) fun q => G q * wedge (Schur.k q) (Schur.Window.unit a) i j := by
    simp only [rowCoef,div_mul_eq_mul_div,sum_mul,← sum_div]
    rw [sum_comm]
    congr 1
    refine sum_congr rfl fun q _ => ?_
    rw [mul_left_comm _ (G q),← row_wave y i j a k q o,mul_sum]
    exact sum_congr rfl fun z _ => by ring
  simpa only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    mul_zero,sub_zero] using congrArg Complex.re e

def symbolRow (F : Axis → Axis → Mode M → ℂ) (o : Site M) (k : Axis) (v : Face M) : ℝ :=
  if v.1.2 = k then (rowCoef (feet v-o) (F v.1.1.2 v.2)).re else 0

def outputAt (F : Axis → Axis → Mode M → ℂ) (a : Axis) (q : Mode M) :=
  ∑ i, ∑ j, F i j q * wedge (Schur.k q) (Schur.Window.unit a) i j

lemma linear_coef {ι : Type} [Fintype ι] (o : Site M) (G : ι → Mode M → ℂ) :
    rowCoef o (fun q => ∑ v, G v q) = ∑ v, rowCoef o (G v) := by
  simp only [rowCoef,mul_sum,← sum_div]
  rw [sum_comm]

lemma join :
    ∑ v, symbolRow F o k v * incidence v ((y,a),b) =
      if b = k then (rowCoef (y-o) (outputAt F a)).re else 0 := by
  rw [reindex]
  simp only [symbolRow,ite_mul,zero_mul,sum_ite_eq',mem_univ,if_true,feet,AnalyticHistory.tail]
  by_cases h : b = k
  · subst b
    simp only [if_true,contribution]
    unfold outputAt
    rw [linear_coef (y-o) (fun i q => ∑ j, F i j q * wedge (Schur.k q) (Schur.Window.unit a) i j),Complex.re_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [linear_coef (y-o) (fun j q => F i j q * wedge (Schur.k q) (Schur.Window.unit a) i j),Complex.re_sum]
  simp [other_color y _ _ a k b _ h,h]

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
