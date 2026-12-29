import GaugeTree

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

variable (P₁ : Potential l M) (S : EdgeRows l M)
    (q : Representative B P₁ S r c)

def code (l : ℕ+) (v : Row M) : Series (Letter l M) :=
  ∑ j, letter (.inr j) (↑(8*v j):ℂ)

lemma support_one {I : Type} {T : Series I} (p : ∀ m, deg m ≠ 1 → entry m T = 0) :
    degreePart 1 T = T := by
  apply same
  intro m
  rw [degreePart,select_entry]
  split
  · rfl
  exact (p m ‹_›).symm

lemma letter_support {I : Type} (i : I) (t : ℂ) (m : I →₀ ℕ) (p : deg m ≠ 1) :
    entry m (letter i t) = 0 := by
  rw [letter,readAtom,if_neg]
  rintro rfl
  simp [degree_count] at p

theorem code_entry (l : ℕ+) (v : Row M) (m : Letter l M →₀ ℕ) (p : deg m ≠ 1) :
    entry m (code l v) = 0 := by
  change projection m (code l v) = 0
  rw [code,map_sum]
  exact sum_eq_zero fun j _ => letter_support _ _ _ p

theorem code_cost (y : Site (fine l M)) (v : Row M) :
    cost (w (marks l M) hr {scaledSite l y}) (code l v) ≤ 8*mass l r y v := by
  rw [code,mass,mul_sum]
  refine (sumCost _ _ _).trans (sum_le_sum fun j _ => ?_)
  have e : (w (marks l M) hr {scaledSite l y}).val (Finsupp.single (.inr j) 1) =
      Real.exp (r * dist (scaledSite l y) (rawMark l M j)) := by
    simp [w,marks,Finsupp.support_single,Metric.diam_pair]
  rw [letter,atomCost,e,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num :
    (0:ℝ)<8),mul_left_comm]

theorem code_read (v : Row M) (y : Variables l M) (h : Box (argumentAt y)) :
    evaluateReal (code l v) (argumentAt y) = (pairing v y.1:ℂ) := by
  rw [eval_eq _ _ h,code,map_sum,pairing,Complex.ofReal_sum]
  refine sum_congr rfl (fun j _ => ?_)
  rw [letter_eval,← Complex.ofReal_mul]
  change (↑((1/4*((1/2)*y.1 j)) * (8*v j)):ℂ) = _
  congr 1
  ring

lemma gauge_near :
    Tendsto (gauge P₁) (𝓝 0) (𝓝 0) := by
  have d : Continuous (gauge P₁) := by
    unfold gauge pairing
    fun_prop
  have z : gauge P₁ 0 = 0 := by funext y k; simp [gauge,pairing]
  simpa only [z] using d.tendsto 0

end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
