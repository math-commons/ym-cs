import WSignalFootprint
/-!
# All powers of a two-slot external insertion against a discounted Wilson background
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

def probe (p : Rule n) (d : ℕ+) (s : ι → Piece e) (J : Finset ι)
    (U : Finset (Fin m)) : Series (Fin m) →L[ℝ] ℂ :=
  discount s J • (node p (Panel.factor d) e U).comp
    (ContinuousLinearMap.mul ℝ _ (exp (∑ i ∈ J, (s i).series)))

lemma probe_def (U : Finset (Fin m)) :
    probe p d s J U F = discount s J * node p (Panel.factor d) e U
    (exp (∑ i ∈ J, (s i).series) * F) := rfl

lemma probe_one (U : Finset (Fin m)) :
    probe p d s J U 1 = process p (Panel.factor d) s J U := by
  rw [probe_def,mul_one]
  rfl

lemma probe_mul (U : Finset (Fin m)) (G : Series (Fin m)) :
    probe p d s J U (F * G) = act F (fun V => probe p d s J V G) U := by
  simp_rw [probe_def]
  rw [act_node,mul_left_comm]

lemma probe_blank :
    probe p d s J ∅ F =
    discount s J * Panel.decode p (Panel.factor d) e 1 (exp (∑ i ∈ J, (s i).series) * F) := by
  rw [probe_def,exact_node,Square.key_empty,
    show (atom (0:Fin m →₀ ℕ) 1 : Series (Fin m)) = 1 by
      rw [atom,← AddMonoidAlgebra.one_def,UniformSpace.Completion.coe_one],one_mul]

variable (t : Budget p (Panel.factor d) s J d level debt)
  (b : ∀ j, (∑ k ∈ J, toll s j k) ≤ M) (nn : 0 ≤ M)
  (h : TwoSlots e F)

include t b nn h

theorem Budget.probe_power (k : ℕ) (U : Finset (Fin m)) :
    ‖probe p d s J U (F^k) - probe p d s ∅ U (F^k)‖ ≤
    ‖F‖^k * (((∑ j ∈ J, debt j) + ((footprint e U).card + 2*(k:ℝ))*M) *
      Real.exp (∑ j ∈ J, debt j)) := by
  induction k generalizing U with
  | zero =>
    simpa only [pow_zero,probe_one,one_mul,Nat.cast_zero,mul_zero,add_zero] using
      (t.excursion p U J b le_rfl)
  | succ k ih =>
    rw [pow_succ',probe_mul,probe_mul,← act_sub,pow_succ',mul_assoc]
    have a : 0 ≤ ∑ j ∈ J, debt j := sum_nonneg fun _ hj => t.debt_nn _ hj
    apply h.act U _ (by positivity)
    intro V v
    rw [Pi.sub_apply]
    refine (ih V).trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ nn))
      (Real.exp_pos _).le) (by positivity))
    have e₀ : ((footprint e V).card:ℝ) ≤ (footprint e U).card + (2:ℝ) := by exact_mod_cast v
    push_cast
    linarith only [e₀]

#print axioms probe_one
#print axioms probe_mul
#print axioms probe_blank
#print axioms Budget.probe_power
end Rod
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
