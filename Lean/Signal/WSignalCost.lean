import WSignalProbe
import WSignalCubic
/-!
# Discounting the quadratic truncation of the exchange exponential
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
open Matrix NormedSpace

namespace Rod
open Panel
variable {m n : ℕ} {e : Fin m → Fin n × Color × Color}
  {ι : Type} {s : ι → Piece e} {J : Finset ι}
  {d : ℕ+} {level : ι → ℕ} {debt : ι → ℝ}
  {p : Rule n} {M : ℝ} {F : Series (Fin m)}

def priceTwo (D M : ℝ) := 3 * ((D+4*M)*Real.exp D)

variable (t : Budget p (Panel.factor d) s J d level debt)
  (b : ∀ j, (∑ k ∈ J, toll s j k) ≤ M) (nn : 0 ≤ M)
  (h : TwoSlots e F)

include t b nn h

lemma Budget.two_cost {k : ℕ} (v : k ≤ 2) (u : ‖F‖ ≤ 1) :
    ‖probe p d s J ∅ (F^k) - probe p d s ∅ ∅ (F^k)‖ ≤
    ((∑ j ∈ J, debt j) + 4*M) * Real.exp (∑ j ∈ J, debt j) := by
  have g := t.probe_power b nn h k ∅
  have a : 0 ≤ ∑ j ∈ J, debt j := sum_nonneg fun _ hj => t.debt_nn _ hj
  simp only [footprint,image_empty,card_empty,Nat.cast_zero,zero_add] at g
  refine g.trans ((mul_le_of_le_one_left (by positivity)
    (pow_le_one₀ (norm_nonneg _) u)).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ nn)) (Real.exp_pos _).le))
  have v₀ : (k:ℝ) ≤ 2 := by exact_mod_cast v
  linarith only [v₀]

theorem Budget.two (u : ‖F‖ ≤ 1) :
    ‖probe p d s J ∅ (quadratic F) - Panel.decode p (Panel.factor d) e 1 (quadratic F)‖ ≤
    priceTwo (∑ j ∈ J, debt j) M := by
  have z : probe p d s ∅ ∅ (quadratic F) =
      Panel.decode p (Panel.factor d) e 1 (quadratic F) := by
    simp [probe_blank,discount]
  have a := t.two_cost b nn h (k:=0) (by decide) u
  have c := t.two_cost b nn h (k:=1) (by decide) u
  have f := t.two_cost b nn h (k:=2) (by decide) u
  rw [pow_zero] at a
  rw [pow_one] at c
  rw [← z,quadratic,map_add,map_add,map_add,map_add,map_smul,map_smul,
    add_sub_add_comm,add_sub_add_comm,← smul_sub]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add a c)) le_rfl).trans ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2),priceTwo]
  linarith only [f,norm_nonneg (probe p d s J ∅ (F^2)-probe p d s ∅ ∅ (F^2))]

#print axioms priceTwo
#print axioms Budget.two_cost
#print axioms Budget.two
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
