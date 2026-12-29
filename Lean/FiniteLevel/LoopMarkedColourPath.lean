import LoopMarkedSelectMatrix
/-!
# A finite color sum contracts to the ordered matrix product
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

abbrev Path (n : ℕ) := Fin (n+1) → Color
def left (η : Path n) (i : Fin n) := η i.castSucc
def right (η : Path n) (i : Fin n) := η i.succ

def term (D : Fin n → Block) (η : Path n) :=
  ∏ i, D i (left η i) (right η i)

lemma prepend (D : Fin (n+1) → Block) (x : Color) (η : Path n) :
    term D (Fin.cons x η) = D 0 x (η 0) * term (D ∘ Fin.succ) η := by
  rw [term,Fin.prod_univ_succ]
  simp [term,left,right]

theorem collapse (D : Fin n → Block) (B : Color → Color → ℂ) :
    (∑ η : Path n, B (η 0) (η (Fin.last n)) * term D η) =
      ∑ i, ∑ j, B i j * (List.ofFn D).prod i j := by
  induction n generalizing B with
  | zero =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin 1 => Color)),Fintype.sum_prod_type]
    simp [term,Fin.consEquiv,Matrix.one_apply]
  | succ n ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+2) => Color)),Fintype.sum_prod_type,
      List.ofFn_succ,List.prod_cons]
    apply sum_congr rfl
    intro x _
    refine Eq.trans ?_ (Eq.trans (ih (D ∘ Fin.succ) (fun i j => B x j * D 0 x i)) ?_)
    · apply sum_congr rfl
      intro η _
      change B _ _ * term D (Fin.cons x η) = _
      rw [prepend]
      change B ((Fin.cons x η : Path (n+1)) 0) ((Fin.cons x η : Path (n+1)) (Fin.last n).succ) * _ = _
      rw [Fin.cons_zero,Fin.cons_succ,mul_assoc]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [Matrix.mul_apply,Finset.mul_sum]
    exact sum_congr rfl (fun i _ => mul_assoc _ _ _)

#print axioms prepend
#print axioms collapse
end ColourPath
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

