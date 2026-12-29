import LoopMarkedPairSumDistance
/-!
# Detecting every Gram coefficient with a single diagonal color tag
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable

open scoped Matrix.Norms.L2Operator
open Matrix
namespace PairSum
open Ink (slot)
open Rod (Piece lives footprint)
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable {l : ℕ+} {ε δ : ℝ} (e : Fin m → Fin n × Color × Color)
    (U : Fin n → Model l M ε δ) (A B : Fin n → Fin n → ℝ)
variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (q : Fin n → Site (fine l M)) {σ : ℝ} (hσ : 0 ≤ σ)
    (Y : Series (Var M m)) {b r : ℝ}
    (h : ∀ i, cost (leaves hσ (q ∘ slot (Panel.labels g)) i) (touch (Slot.labels M i) Y) ≤ b)
    (k : Calculated (q ∘ slot (Panel.labels g)) (Ink.left (Panel.labels g))
      (Ink.right (Panel.labels g)) (U ∘ slot (Panel.labels g)) Y hσ r) (i j : Fin n)

lemma tagged_inj : Function.Injective (Panel.index g) :=
  Function.LeftInverse.injective (g:=slot (Panel.labels g)) (Panel.index_slot g)

lemma tag_left : Ink.left (Panel.labels g) (Panel.index g i) = 0 := by
  simp [Ink.left,Panel.labels,Panel.index]

lemma tag_right : Ink.right (Panel.labels g) (Panel.index g i) = 0 := by
  simp [Ink.right,Panel.labels,Panel.index]

lemma detects :
    |gram U i j| ≤ 2 * ‖predicted
      (singleEntry (U ∘ slot (Panel.labels g)) (Ink.left (Panel.labels g)) (Ink.right (Panel.labels g)))
      (fullPair (U ∘ slot (Panel.labels g)) (Ink.left (Panel.labels g)) (Ink.right (Panel.labels g)))
      (Panel.index g i) (some (Panel.index g j))‖ := by
  simp only [predicted,fullPair,Function.comp_apply,Panel.index_slot,tag_left,tag_right,
    casimir_zero,gram]
  split
  next e =>
    have z := tagged_inj g e
    subst j
    rw [norm_div,Complex.norm_ofNat,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg,norm_one]
    linarith
  next =>
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_neg,norm_one]
    linarith [abs_nonneg (ε^2 * pairing (U i).p (U j).p)]

#print axioms tagged_inj
#print axioms tag_left
#print axioms tag_right
#print axioms detects
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

