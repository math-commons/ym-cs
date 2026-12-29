import GaugeEncoding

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

variable (v : Row M) (i : Edge l M) (k : Axis)

def withHigh (η : ℝ) (i : Edge l M) (k : Axis) (v : Row M) :=
  code l v + (4*η) • freeIn i k

lemma high_entry (m : Letter l M →₀ ℕ) (p : deg m ≠ 1) :
    entry m (freeIn i k) = 0 := by
  rw [freeIn]
  split
  · exact map_zero (projection m)
  exact letter_support _ _ m p

theorem withHigh_pure (η : ℝ) :
    degreePart 1 (withHigh η i k v) = withHigh η i k v := by
  apply support_one
  intro m p
  rw [withHigh,AbsoluteSeries.add,AbsoluteSeries.scale,code_entry _ _ _ p,
    high_entry _ _ _ p,smul_zero,add_zero]

theorem withHigh_cost (p : 0 ≤ η) :
    cost (w (marks l M) hr {scaledSite l i.1}) (withHigh η i k v) ≤
      8*mass l r i.1 v + 4*η := by
  refine (addCost _ _ _).trans (add_le_add (code_cost hr _ _) ?_)
  rw [scaleCost,abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (free_fit hr i k)

lemma free_reading (y : Variables l M) (h : Box (argumentAt y)) :
    evaluate (unitPoint (argumentAt y) h) (freeIn i k) =
      (↑((1/4:ℝ) * fill (vector y.2) i k):ℂ) := by
  rw [freeIn,fill]
  split
  · simp
  rw [letter_eval,mul_one]
  rfl

theorem withHigh_read (η : ℝ) (y : Variables l M) (h : Box (argumentAt y)) :
    evaluateReal (withHigh η i k v) (argumentAt y) =
      (↑(pairing v y.1 + η*fill (vector y.2) i k):ℂ) := by
  rw [withHigh,sum_read h,code_read _ _ h,eval_eq _ _ h,map_smul,free_reading,Complex.real_smul,
    ← Complex.ofReal_mul,← Complex.ofReal_add]
  congr 1
  ring

theorem raw_value (η : ℝ) (y : Variables l M) :
    fill (highField B η 1 y.1 y.2) i k = fill (response B (assemble M y.1)) i k +
      η * fill (vector y.2) i k := by
  rw [highField,atField,one_smul,mul_one,fill,fill,fill]
  split
  · simp
  rfl

def smoothed (η : ℝ) : Lift l M :=
  fun j => withHigh η j.1 j.2 (S j.1 j.2)

variable (q₂ : Representative B P₁ S (r+r) c)
include q₂ in
theorem smoothed_bound (p : 0 ≤ η) (v : 8*c+4*η ≤ δ/2) :
    accepts hr (δ/2) (smoothed S η) :=
  fun j => (withHigh_cost (add_nonneg hr hr) _ j.1 j.2 p).trans
    ((add_le_add_left (mul_le_mul_of_nonneg_left (q₂.row j.1 j.2) (by norm_num : (0:ℝ) ≤ 8))
      (4*η)).trans v)

end MatrixData
end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
