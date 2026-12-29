import LoopMarkedRodLimit
/-!
# A simultaneous induction bound for all earlier subfamilies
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
namespace Rod
open Ink (slot)
open Panel
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable (p : Rule n) (a : ℂ) (e : Fin m → Fin n × Color × Color)
    (U V : Finset (Fin m)) (F G H : Series (Fin m))
open NormedSpace
variable {e} {ι : Type} (s : ι → Piece e) (P Q : Finset ι) (i : ι)
variable (J : Finset ι) (d : ℕ+) (level : ι → ℕ) (debt : ι → ℝ)

def Major (P : Finset ι) : Prop :=
  ∀ Q ⊆ P, ∀ U, ‖process p a s Q U‖ ≤ cap s d debt P U

lemma unit_slot (j : Fin n) : ‖(1 : Fin n → Block) j‖ ≤ 1 := by
  simp

lemma cap_origin : cap s d debt ∅ U = ‖Panel.factor d‖ ^ U.card := by
  rw [cap,sum_empty,zero_sub,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by positivity),
    factor_norm,inv_pow]

lemma start : Major p (Panel.factor d) s d debt ∅ := by
  intro Q h U
  rw [subset_empty.mp h,base,cap_origin]
  exact weighted_norm p _ e _ 1 unit_slot

variable {p a s J d level debt} (b : Budget p a s J d level debt) (h : P ⊆ J)
    (g : Major p a s d debt P) (q : Q ⊆ P)

include b h g q in
lemma Major.insertion :
    ‖act (s i).series (process p a s Q) U‖ ≤ (s i).cost * cap s d debt P U := by
  have y := (cap_pos U s P d debt).le
  exact (act_bound U _ _ y (fun V => (g Q q _).trans (b.cap_union U V P h))).trans
    (mul_le_mul_of_nonneg_right (s i).bound y)

#print axioms Major
#print axioms cap_origin
#print axioms start
#print axioms Major.insertion
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

