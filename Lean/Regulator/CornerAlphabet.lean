import RetainedField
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

namespace Retained
open Conversion YMCS.Ward
variable {s₀ : ℝ} (hs : 0 ≤ s₀)
variable (rate : s₀ ≤ r*(1/l.val)) (T : Fields M)
  (cut : Rows (fineMark M) (fineMark M) hr c T) (small : c ≤ 1)
  (ang : ConversionAt Angular.test (t/2) T)
  (p₀ : 0 < t) (pos : 0 < σ) (edgeCost : Real.exp (r*3) * (σ⁻¹*(t/2)) ≤ 1)

lemma corner_letters :
    Rows (Conversion.expand ∘ rawMark l M) (TwoFields.corners l M) hs 1 variableRow := by
  intro i
  rw [variableRow,atomCost]
  simp [w,Finsupp.support_single,TwoFields.corners,rawMark,
    Conversion.expand,Slice.corner,scaledSite,AnalyticHistory.tail,resize,locate]

include hr hs rate in
lemma reprice (y : Scaled l M) (F : OutputSeries M) :
    cost (w (TwoFields.corners l M) hs {Conversion.expand y}) F ≤
    cost (w (rawMark l M) hr {y}) F := by
  have f := move (TwoFields.corners l M) hs (rawMark l M) hr {y}
    Conversion.expand F variableRow (expanding rate) (corner_letters hs)
  rwa [Set.image_singleton,AbsoluteComposition.identity] at f

def centered (Y : Displacement l M) (T : Fields M) (i : Slot l M) :=
  subst (Y i) (front T)

include rate cut small in
theorem centered_cost (cp : Rows loc (rawMark l M) hr D Y) :
    Rows (markAt l M) (TwoFields.corners l M) hs D (centered Y T) :=
  fun i => (reprice hr hs rate (loc i) _).trans (packed_shift hr cut small cp i)

def boundary (l : ℕ+) (M : Shape) (σ t : ℝ) :
    WilsonFree.Input (fine l M) (AngleSlot M) :=
  fun e i => if crossing l M e then (σ⁻¹*(t/2)) • variableRow (down l M e,i) else 0

include rate hr p₀ pos edgeCost in
theorem boundary_cost :
    WilsonFree.Fits (TwoFields.corners l M) hs (boundary l M σ t) 1 := by
  intro e i
  rw [boundary]
  split
  · let j := (down l M e,i)
    have w₀ : cost (w (rawMark l M) hr {rawMark l M j}) (variableRow j) = 1 := by
      rw [variableRow,atomCost]
      simp [w,Finsupp.support_single]
    refine (reprice hr hs rate (scaledSite l e.1) _).trans ?_
    rw [scaleCost,abs_of_pos (by positivity : 0 < σ⁻¹*(t/2))]
    have z : dist (scaledSite l e.1) (rawMark l M j) ≤ 3 := by
      rw [dist_comm]
      exact pin_bound e.1
    have x := moveCost (rawMark l M) hr (scaledSite l e.1) (rawMark l M j) (variableRow j)
    rw [w₀,mul_one] at x
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right (x.trans (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left z hr))) (by positivity)).trans edgeCost
  rw [zeroCost]
  norm_num

end Retained
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
