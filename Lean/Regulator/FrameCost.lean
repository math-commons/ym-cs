import FrameEntries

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

variable {p₀ q₀ : ℝ}

def width (p : ℝ) := 2*p+3*p^2

lemma block_price (e : Free l M) (a : Axis)
    (c : Rows loc (rawMark l M) hr p₀ Y) (b : Axis) :
    cost ((geo l M hr).edge (e,a) (e,b)) (tile (fun k => Y (e,k)) a b) ≤
      (if a = b then 0 else p₀) + p₀^2 := by
  have t : (geo l M hr).edge (e,a) (e,b) = centerWeight e hr := by
    simp [geo,SpatialCost.actual,SpatialCost.positions,centerWeight,w,loc]
  rw [t,tile]
  refine (addCost _ _ _).trans (add_le_add (spin_price _ _ (fun j => c (e,j)) a b) ?_)
  rw [sq]
  exact (attach _ hr (Set.mem_singleton (anchor l M e)) _ _).trans
    (mul_le_mul (c (e,a)) (c (e,b)) (SpatialCost.nonneg _ _) ((SpatialCost.nonneg _ _).trans (c (e,a))))

lemma count (T : SeriesMat l M) (v : ∀ e a b,
    cost ((geo l M hr).edge (e,a) (e,b)) (T (e,a) (e,b)) ≤
      (if a = b then 0 else p₀) + p₀^2)
    (o : ∀ i j : Slot l M, i.1 ≠ j.1 → T i j = 0) :
    KernelRows.Rows (geo l M hr) T (width p₀) := by
  rintro ⟨e,a⟩
  rw [Fintype.sum_prod_type,sum_eq_single e]
  · refine (sum_le_sum fun k _ => v e a k).trans_eq ?_
    fin_cases a <;> simp [Fin.sum_univ_three,width] <;> ring
  · intro f _ h
    exact sum_eq_zero fun j _ => by rw [o _ _ (Ne.symm h),zeroCost]
  simp

theorem adjust_price (c : Rows loc (rawMark l M) hr p₀ Y) :
    KernelRows.Rows (geo l M hr) (adjust Y) (width p₀) ∧
    KernelRows.Rows (geo l M hr) (adjust Y)ᵀ (width p₀) := by
  constructor
  · apply count hr
    · intro e a b
      simpa only [adjust,Matrix.of_apply,if_true] using block_price hr Y e a c b
    intro i j f
    simp [adjust,f]
  apply count hr
  · intro e a b
    simp only [Matrix.transpose_apply,adjust,Matrix.of_apply,if_true]
    simp only [eq_comm (a := a) (b := b)]
    exact block_price hr Y e b c a
  intro i j f
  simp [adjust,Ne.symm f]

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
