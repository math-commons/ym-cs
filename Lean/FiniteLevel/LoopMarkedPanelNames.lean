import LoopMarkedPanelFill
/-!
# Exact repeated-entry coding without a color or support loss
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
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val) (p : Rule n)
    (D : Fin n → Block) (F : Series (Fin m))
open NormedSpace

def repeatCode (d : ℕ+) (n : ℕ) : Fin (d.val*(4*n)) ≃ Fin (4*n) × Fin d.val :=
  Fintype.equivOfCardEq (by simp [mul_comm])
def labels (j : Fin m) := code n (g j).1
def index (i : Fin n) := g.symm ((code n).symm (i,0,0),0)

theorem index_slot (i : Fin n) : slot (labels g) (index g i) = i := by
  simp [slot,labels,index]

def factor (d : ℕ+) := (d.val:ℂ)⁻¹

lemma factor_norm (d : ℕ+) : ‖factor d‖ = (d.val : ℝ)⁻¹ := by simp [factor]
lemma factor_bound (d : ℕ+) : ‖factor d‖ ≤ 1 := by
  rw [factor_norm]
  exact inv_le_one_of_one_le₀ (by exact_mod_cast d.pos)

lemma repeated_sum (f : Fin (4*n) → Block) :
    (∑ j, factor d • f (g j).1) = ∑ j, f j := by
  rw [g.sum_comp (fun x => factor d • f x.1),Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  have h : (d.val : ℂ) ≠ 0 := by exact_mod_cast d.ne_zero
  change (∑ _ : Fin d.val, factor d • f j) = f j
  rw [sum_const,card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    factor,mul_inv_cancel₀ h,one_smul]

def gradient (j : Fin m) := entryDiff (code n) D (g j).1

lemma insert_repeat :
    filling (labels g) univ 1 (fun j => factor d * gradient g D j) = D := by
  have w := insert_all (code n) D
  refine Eq.trans ?_ w
  funext i
  unfold filling
  congr 1
  refine Eq.trans ?_ (repeated_sum g _)
  apply sum_congr rfl
  intro j _
  dsimp only [gradient, Ink.basis, slot, labels, Ink.left, Ink.right]
  split <;> simp [mul_smul]

#print axioms index_slot
#print axioms factor_norm
#print axioms factor_bound
#print axioms repeated_sum
#print axioms insert_repeat
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

