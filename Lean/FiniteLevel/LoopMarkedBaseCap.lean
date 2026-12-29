import LoopMarkedCoverTestsScheme
/-!
# Subtracting a common background price from the chronological induction bound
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

def rebated (B : ℝ) (P : Finset ι) (U : Finset (Fin m)) :=
  cap s d debt P U * Real.exp (-B)

def Advanced (B : ℝ) (P : Finset ι) : Prop :=
  ∀ Q ⊆ P, ∀ U, ‖process p a s Q U‖ ≤ rebated s d debt B P U

variable {B : ℝ}

lemma rebate_pos (B : ℝ) : 0 < rebated s d debt B P U :=
  mul_pos (cap_pos U s P d debt) (Real.exp_pos _)

lemma rebate_next (B : ℝ) (h : i ∉ P) :
    rebated s d debt B (insert i P) U = Real.exp (fee s debt U i) * rebated s d debt B P U := by
  rw [rebated,rebated,cap_next U P i h,mul_assoc]

variable {p a s J d level debt} (b : Budget p a s J d level debt) (h : P ⊆ J)

include b h in
theorem Budget.rebate_mono (q : Q ⊆ P) :
    rebated s d debt B Q U ≤ rebated s d debt B P U :=
  mul_le_mul_of_nonneg_right (b.cap_mono U P Q h q) (Real.exp_pos _).le

include b h in
theorem Budget.rebate_union :
    rebated s d debt B P (U ∪ V) ≤ rebated s d debt B P U :=
  mul_le_mul_of_nonneg_right (b.cap_union U V P h) (Real.exp_pos _).le

#print axioms rebate_pos
#print axioms rebate_next
#print axioms Budget.rebate_mono
#print axioms Budget.rebate_union
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

