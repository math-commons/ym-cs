import CurlSamples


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

lemma penalty_at (p₁ : 0 ≤ r) :
    Powers.penalty r l x y ≤ Real.exp (r*3)*Real.exp (r * dist (locate (parent l M x)) (locate y)) := by
  have w := pin_bound x
  rw [dist_comm] at w
  have v := (dist_triangle (scaledSite l x) (Slice.corner l M (parent l M x)) (Slice.corner l M y)).trans
    (add_le_add w (separation (parent l M x) y l).le)
  rw [Powers.penalty,Powers.unitAt,Powers.unitAt,← Real.exp_add,← mul_add,
    YMCS.Ward.Path.scaled (by positivity)]
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ p₁
  rw [Slice.corner,scaledSite,scaledSite,YMCS.Ward.Path.scaled (by positivity),one_div] at v
  exact v

def price (s B : ℝ) := 3*(3*(Real.exp (decayAt s/2*3)*(2*B*RootCount.price 3 (decayAt s/2) 0)))

include p₀ q₀ v₀ in
lemma cost_wave (f : Mode M → ℂ) (h : Samples s₀ B₀ f) :
    ∑ y, |(rowCoef (y-parent l M x) f).re| * Powers.penalty (decayAt s₀/2) l x y ≤
      Real.exp (decayAt s₀/2*3)*(2*B₀*RootCount.price 3 (decayAt s₀/2) 0) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (price_wave (parent l M x) p₀ q₀ v₀ f h)
    (Real.exp_pos _).le)
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [mul_left_comm (Real.exp _)]
  exact mul_le_mul_of_nonneg_left (penalty_at x y (half_pos (decay_pos p₀)).le) (abs_nonneg _)

include p₀ q₀ v₀ in
lemma symbol_price (h : ∀ i j, Samples s₀ B₀ (F i j)) :
    carries (decayAt s₀/2) l x feet (symbolRow F (parent l M x) k) ≤ price s₀ B₀ := by
  rw [carries,reindex]
  simp only [symbolRow,feet,AnalyticHistory.tail]
  have u (p : ℝ) (a : ℝ) :
      ∑ b : Axis, |if b = k then a else 0| * p = |a| * p := by
    rw [sum_eq_single k]
    · simp
    · intro v _ w
      simp [w]
    simp
  simp only [u]
  have e := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ)
    (fun j _ => cost_wave x p₀ q₀ v₀ (F i j) (h i j)))
  simpa only [price,sum_const,card_univ,Axis,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] using e

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
