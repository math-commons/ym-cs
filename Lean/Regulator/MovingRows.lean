import RealSpectralDisk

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

open Conversion
variable {s₀ z d₀ : ℝ} (hs : 0 ≤ s₀) (dr : s₀ ≤ r*(1/l.val))
  (T : Fields M) (V : SeriesMat l M)
  (f : Rows (rawMark l M) (rawMark l M) hr 1 (front T))
  (a₁ : KernelRows.Rows (geo l M hr) V d₀)
  (hz : 0 ≤ z)

def back (i : AngleSlot M) : Series (Letter l M) := subst (front T i) Conversion.ext

include f dr in
lemma back_rows : Rows (Conversion.expand ∘ rawMark l M) (mix l M) hs 1 (back T) := by
  intro i
  have g := move (mix l M) hs (rawMark l M) hr {rawMark l M i} Conversion.expand
    (front T i) Conversion.ext (expanding dr) (outer hs)
  rw [Set.image_singleton] at g
  exact g.trans (f i)

def base (i : Slot l M) : Series (Letter l M) := subst (Y i) (back T)

include f dr in
lemma base_price (c : Rows loc (rawMark l M) hr d₀ Y) :
    Rows (markAt l M) (mix l M) hs d₀ (base Y T) := by
  intro i
  have g := move (mix l M) hs (rawMark l M) hr {loc i} Conversion.expand
    (Y i) (back T) (expanding dr) (back_rows hr hs dr T f)
  rw [Set.image_singleton] at g
  exact g.trans (c i)

lemma forget {I U : Type} [PseudoMetricSpace U] [Finite U] (p : I → U)
    (x y : U) (G : Series I) :
    cost (w p hs {x}) G ≤ cost (w p hs {x,y}) G := by
  exact (SpatialCost.converges _ G).tsum_le_tsum (fun m =>
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
      (Metric.diam_mono (Set.union_subset_union_left _ (by simp)) (Set.toFinite _).isBounded)
      hs)) (norm_nonneg _)) (SpatialCost.converges _ G)

def matrixSlot (i j : Slot l M) := subst (V i j) (back T) * Conversion.int j

include f dr in
lemma slot_price : cost (w (mix l M) hs {markAt l M i}) (matrixSlot T V i j) ≤
    cost ((geo l M hr).edge i j) (V i j) := by
  have g := move (mix l M) hs (rawMark l M) hr {loc i,loc j} Conversion.expand
    (V i j) (back T) (expanding dr) (back_rows hr hs dr T f)
  rw [Set.image_insert_eq,Set.image_singleton] at g
  rw [geo,Jacobian.double_cost]
  refine (forget hs _ _ (markAt l M j) _).trans ?_
  refine (attach _ hs (show markAt l M j ∈ ({markAt l M i,markAt l M j} : Set _) by simp)
    _ _).trans ?_
  exact (mul_le_of_le_one_right (SpatialCost.nonneg _ _) (Conversion.inner hs j)).trans g

def gaussian (z : ℝ) (i : Slot l M) := z • ∑ j, matrixSlot T V i j

include f dr hz a₁ in
theorem gaussian_price :
    Rows (markAt l M) (mix l M) hs (z*d₀) (gaussian T V z) := by
  intro i
  rw [gaussian,scaleCost,abs_of_nonneg hz]
  exact mul_le_mul_of_nonneg_left ((sumCost _ _ _).trans
    ((sum_le_sum fun j _ => slot_price hr i j hs dr T V f).trans (a₁ i))) hz

end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
