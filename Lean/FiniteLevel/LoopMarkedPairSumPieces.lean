import LoopMarkedPairSumChoice
/-!
# Concrete hard-core packets for stationary fillers, diagonal scalars and Gram pairs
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


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val)
    (i j : Fin n) (D : Fin n → Block) (y : ℝ)
    (p : Panel.Rule n)

def mass (d : ℕ+) (y : ℝ) := copies d * (copies d * (|y| * 3/2))

lemma mass_covers : ‖scalar y‖ ≤ mass d y := by
  have h : 0 ≤ |y| * 3/2 := by positivity
  rw [mass,scalar_norm,mul_comm 3]
  exact (le_mul_of_one_le_left h (copies_one _)).trans
    (le_mul_of_one_le_left (mul_nonneg (charge_nn _) h) (copies_one _))

def filler : Piece (Panel.labels g) where
  series := single (Panel.labels g) i (D i - 1)
  body := {i}
  hull := {i}
  inside := le_rfl
  active := singleton_nonempty _
  exactly := single_body _ _ _
  scalar := 0
  cost := ‖single (Panel.labels g) i (D i - 1)‖
  bound := le_rfl
  trace := norm_zero.le.trans (norm_nonneg _)

def self : Piece (Panel.labels g) where
  series := single (Panel.labels g) i (solo y)
  body := {i}
  hull := {i}
  inside := le_rfl
  active := singleton_nonempty _
  exactly := single_body _ _ _
  scalar := scalar y
  cost := mass d y
  bound := (single_norm _ _ _).trans (by
    rw [scaled_norm,mul_comm 3,mass]
    exact le_mul_of_one_le_left (mul_nonneg (charge_nn _) (by positivity)) (copies_one _))
  trace := mass_covers y

def couple {p : Panel.Rule n} {i j : Fin n} (w : Choice p i j) : Piece (Panel.labels g) where
  series := cross (Panel.labels g) i j y
  body := {i,j}
  hull := w.hull
  inside := insert_subset_iff.mpr ⟨w.left,singleton_subset_iff.mpr w.right⟩
  active := insert_nonempty ..
  exactly := cross_body _ _ _ _
  scalar := w.amount y
  cost := mass d y
  bound := cross_norm _ _ _ _
  trace := by
    rw [Choice.amount]
    split
    · exact mass_covers _
    rw [norm_zero]
    exact (norm_nonneg _).trans (mass_covers _)

#print axioms mass_covers
#print axioms filler
#print axioms self
#print axioms couple
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

