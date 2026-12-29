import LoopMarkedPairSumWrap
/-!
# Interval cancellation survives products with other traces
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


variable (e : Fin m → Fin n × Color × Color) (i j : Fin n)
    (A : Fin n → Fin n → ℝ) (D : Fin n → Block) (X Y : Block)
    (r t : Fin m) (z : ℂ)
variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
variable (p : Panel.Rule n) (U : Finset (Fin m)) (a : ℂ)
    (y : ℝ)
variable (S : Finset (Fin n))

lemma restrict_pin (f : Fin n → Fin m) (k : Function.Injective f)
    (R : Fin m → Block) :
    pinned (f i) R X ∘ f = pinned i (R ∘ f) X := by
  funext j
  by_cases x : j = i
  · subst j
    rw [Function.comp_apply,pinned_at,pinned_at]
  rw [Function.comp_apply,pinned_off _ _ _ _ (fun e => x (k e)),pinned_off _ _ _ _ x]
  rfl

lemma skip_pin (f : Fin n → Fin m) (k : Fin m) (x : ∀ j, f j ≠ k) (R : Fin m → Block) :
    pinned k R X ∘ f = R ∘ f := funext fun j => pinned_off _ _ _ _ (x j)

lemma separated_fin (r : Fin m) :
    Fin.castAdd m i ≠ Fin.natAdd n r := by
  intro h
  have k := congrArg Fin.val h
  simp only [Fin.val_natAdd,Fin.val_castAdd] at k
  omega

lemma Arc.low (w : Panel.Rule m) (h : Arc p i j S) :
    Arc (p.combine w) (Fin.castAdd m i) (Fin.castAdd m j) (S.image (Fin.castAdd m)) := by
  intro D y a
  have z : Function.Injective (Fin.castAdd m : Fin n → Fin (n+m)) :=
    fun i j u => by have k := congrArg Fin.val u;exact Fin.ext k
  have k := h (D ∘ Fin.castAdd m) (fun i w => y _ (mem_image_of_mem _ w)) a
  simp only [Panel.Rule.combine,Panel.low,Panel.high,restrict_pin _ _ _ z,
    skip_pin _ _ _ (fun i => Ne.symm (separated_fin _ i)),k,neg_mul]

lemma Arc.high (w : Panel.Rule m) (h : Arc p i j S) :
    Arc (w.combine p) (Fin.natAdd m i) (Fin.natAdd m j) (S.image (Fin.natAdd m)) := by
  intro D y a
  have z : Function.Injective (Fin.natAdd m : Fin n → Fin (m+n)) := by
    intro u v x
    have k := congrArg Fin.val x
    simp only [Fin.val_natAdd] at k
    omega
  have k := h (D ∘ Fin.natAdd m) (fun i w => y _ (mem_image_of_mem _ w)) a
  simp only [Panel.Rule.combine,Panel.low,Panel.high,restrict_pin _ _ _ z,
    skip_pin _ _ _ (fun i => separated_fin i _),k,mul_neg]

#print axioms restrict_pin
#print axioms skip_pin
#print axioms Arc.low
#print axioms Arc.high
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

