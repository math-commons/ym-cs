import CurlFrequency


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

def residuePhase (l : ℕ+) (x : Site (fine l M)) :=
  x - start l (parent l M x)

def amplitude (l : ℕ+) (τ : ℝ) (C : Schur.Cov (fine l M)) (x : Site (fine l M))
    (i j a : Axis) (q : Mode M) :=
  ∑ p ∈ Cells.fiber l q, p (residuePhase l x) * modeRow l τ C p i j a

lemma phase_eq (h : p ∈ Cells.fiber l q) :
    p x * foldMode l M p (-y) = q (-(y-parent l M x)) * p (residuePhase l x) := by
  have e := (mem_filter.mp h).2
  subst q
  rw [neg_sub,sub_eq_add_neg,(foldMode l M p).map_add_eq_mul,residuePhase]
  have v : p x = p (start l (parent l M x)) * p (x-start l (parent l M x)) := by
    rw [← p.map_add_eq_mul,add_sub_cancel]
  conv_lhs => rw [v]
  change _ = p (start l (parent l M x)) * _ * _
  ring

lemma scale_remove (hb : 0 < β) (t : ℂ) (u : Angle (fine l M))
    (e : Cells.normalized β u p i =
      modeRow l τ C p i j a * ((Schur.Window.scale (β/l.val) M:ℂ)*foldMode l M p (-y)*t)) :
    (l.val:ℂ)^2 * coeff u p i =
      modeRow l τ C p i j a * foldMode l M p (-y) * t / Fintype.card (Site M) := by
  rw [Cells.normalized,scale_factor,Schur.Window.scale,Complex.ofReal_div,Complex.ofReal_natCast] at e
  have h : (Real.sqrt (β/l.val * Fintype.card (Site M)):ℂ) ≠ 0 := by
    exact Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by positivity)).ne'
  apply mul_left_cancel₀ h
  linear_combination e

lemma reconstruct (u : Angle (fine l M)) (t : ℂ)
    (e : ∀ p, (l.val:ℂ)^2 * coeff u p i =
      modeRow l τ C p i j a * foldMode l M p (-y) * t / Fintype.card (Site M)) :
    (l.val:ℂ)^2 * u x i = t * rowCoef (y-parent l M x) (amplitude l τ C x i j a) := by
  have c : u x i = ∑ p, p x * coeff u p i := by
    have w := (congrFun (congrFun (synthesis u) x) i).symm
    simp only [Finset.sum_apply] at w
    exact w
  rw [c,mul_sum,← sum_fiberwise univ (foldMode l M),rowCoef,← mul_div_assoc,mul_sum,sum_div]
  refine sum_congr rfl fun q _ => ?_
  rw [amplitude,mul_sum,mul_sum,sum_div]
  refine sum_congr rfl fun p hp => ?_
  rw [mul_left_comm,e]
  linear_combination modeRow l τ C p i j a * t / (Fintype.card (Site M):ℂ) * phase_eq x y p q hp

end Frequency
end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
