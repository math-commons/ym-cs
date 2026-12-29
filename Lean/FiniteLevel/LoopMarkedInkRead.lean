import LoopMarkedInkNorm
/-!
# A norm-one readout on all four matrix entries at every occupied slot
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
namespace Ink
variable {m n : ℕ}

variable (e : Fin m → Fin n × Color × Color) (U : Finset (Fin m))
    (D : Fin n → Block) (F : Series (Fin m))
    (j : Fin m) (z : ℂ)

def slot (j : Fin m) := (e j).1
def left (j : Fin m) := (e j).2.1
def right (j : Fin m) := (e j).2.2
def basis (j : Fin m) : Block := Matrix.single (left e j) (right e j) 1

def localSet (i : Fin n) := U.filter (fun j => slot e j = i)

def piece (D : Block) (U : Finset (Fin m)) :=
  if U = ∅ then D else if h : ∃ j, U = {j} then basis e h.choose else 0

lemma piece_single (A : Block) : piece e A {j} = basis e j := by
  have h : ∃ i, ({j} : Finset (Fin m)) = {i} := ⟨j,rfl⟩
  rw [piece,if_neg (singleton_ne_empty _),dif_pos h,(singleton_injective h.choose_spec).symm]

def test (i : Fin n) := piece e (D i) (localSet e U i)
def closure (A : Fin n → Block) := (List.ofFn A).prod.trace / 2
def weight := closure (test e U D)
def readout : Series (Fin m) →L[ℝ] ℂ :=
  collect Square.key (fun U => weight e U D)

theorem respects : Respects (readout e D) := collect_scale _ _

theorem weight_norm (h : ∀ i, ‖D i‖ ≤ 1) : ‖weight e U D‖ ≤ 1 := by
  apply bound
  intro i
  unfold test piece
  split
  · exact h _
  split
  · exact basis_norm _ _
  simp

theorem contract (h : ∀ i, ‖D i‖ ≤ 1) : ‖readout e D F‖ ≤ ‖F‖ := by
  rw [readout,collect_eval]
  refine (norm_sum_le _ _).trans ?_
  have p := AbsoluteSeries.selection F (univ.image Square.key)
  rw [sum_image Square.key_unique.injOn] at p
  exact le_trans (sum_le_sum fun U _ => (norm_mul _ _).le.trans
    (mul_le_of_le_one_left (norm_nonneg _) (weight_norm e U D h))) p

#print axioms piece_single
#print axioms respects
#print axioms weight_norm
#print axioms contract
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
