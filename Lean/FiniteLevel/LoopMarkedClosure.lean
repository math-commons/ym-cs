import LoopMarkedColourPath
/-!
# Normalized trace readout for a family of independently sourced entries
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
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
open scoped YMCS.AbsoluteSeries
open ScoreRows.Propagation ScoreRows.Propagation.Assembly Conversion
variable {N : Shape} (C : Fin n → Chart N t b) (a c : Fin n → Color)
    (hb₁ : b ≤ 1) {v : AngleSlot N → ℝ} (hv : ‖v‖ ≤ b)
namespace ColourPath

def seam (i j : Color) : ℂ := if i = j then 1/2 else 0

def close (η : Path n) : Series (Fin n) →L[ℝ] ℂ :=
  seam (η 0) (η (Fin.last n)) • line (left η) (right η)

theorem close_respects (η : Path n) : Respects (close η) := by
  intro d T
  rw [close,_root_.smul_apply,_root_.smul_apply,
    line_respects _ _ d T,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem closed (D : Fin n → Block) :
    (∑ η : Path n, seam (η 0) (η (Fin.last n)) * term D η) =
      (List.ofFn D).prod.trace / 2 := by
  rw [collapse,Matrix.trace,Finset.sum_div]
  apply sum_congr rfl
  intro i _
  simp [seam,ite_mul]
  ring

def load (C : Fin n → Chart N t b) (η : Path n) :=
  bundle C (left η) (right η) 0 0

def loop (C : Fin n → Chart N t b) (X : Field N) :=
  (List.ofFn (fun i => ((C i).value X).val)).prod.trace / 2

include hb₁ hv in
theorem opened :
    contractAt close (load C) (rc v) = loop C (expPoint t v) := by
  unfold contractAt loop
  rw [← closed]
  apply sum_congr rfl
  intro η _
  rw [close,_root_.smul_apply,smul_eq_mul,load,recovery C _ _ hb₁ hv]
  rfl

#print axioms close_respects
#print axioms closed
#print axioms opened
end ColourPath
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

