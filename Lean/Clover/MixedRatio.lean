import MixedCharges
import Occurrence
/-!
# Deletion and the single occurrence expansion on the full physical ball

These are the mixed counterparts of CountableRows.ratio, LogSeries.rooted
and Occurrence.coefficients. Both sides keep the original, undiscounted
coefficients. The discount enters only the hypothesis.
-/
set_option autoImplicit false
namespace YMCS.Mixed
open Vertices MeasureTheory Finset CountableRows Conditioned
noncomputable section
section
variable {ι α E R : Type*} [LinearOrder ι] [Fintype ι]

variable [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E]
  [NormedCommRing R] (V : Input ι α E R) (P : Parameters)

variable [NormedAlgebra ℝ R] [MeasurableSpace R] [BorelSpace R]
  [SecondCountableTopology R]

open scoped Ring
open NormedSpace

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormOneClass R]
  [NormedAlgebra ℚ R] [CompleteSpace R] [Countable α]

theorem ratio (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (row : Row V P) {A : Finset ι} {x : ι} (hx : x ∈ A) :
    let I := high V P μ A
    let J := high V P μ (A.erase x)
    let z := I*J⁻¹ʳ - 1
    IsUnit I ∧ IsUnit J ∧
      Summable (fun n : ℕ => ‖z^(n+1)‖ / (n+1 : ℝ)) ∧
      ∑' n : ℕ, ‖z^(n+1)‖ / (n+1 : ℝ) ≤ (P.t/P.u)^2 := by
  classical
  let D := V.family P (fixed V P row)
  let T := test V P row
  have same : ∀ y ∈ Metric.closedBall (0:E) (P.δ/P.t), D.Q y = max 1 ‖y‖ := by
    intro y hy
    change Input.Q P y = _
    rw [Input.Q,Input.clip,if_pos (by simpa [Metric.mem_closedBall] using hy)]
  have sym (y : E) : D.Q (-y) = D.Q y := by
    change Input.Q P (-y) = Input.Q P y
    rw [Input.Q,Input.Q,Input.clip_neg,norm_neg]

  have sz : T.C*T.u ≤ 1/1048576 := by
    change P.C * unitPrice P ≤ _
    have hc := zero_lt_one.trans_le P.hc
    unfold unitPrice
    field_simp
    norm_num
  let r := P.δ/P.t
  have hr : 0 < r := div_pos (P.tp.trans_le P.td) P.tp
  have odd : ∀ a, D.degree a = 1 → ∀ X, D.term a (-X) = -D.term a X := V.term_odd P
  letI := prob μ hr
  letI : IsProbabilityMeasure (product (ι := ι) μ r) := by unfold product; infer_instance
  let hp : D.Parity (product μ r) :=
    ⟨Neg.neg, flip μ hr, measurableEmbedding_neg, fun X i => sym (X i), odd⟩
  have ind : Owner.Lists.Independent (product (ι := ι) μ r) :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => law μ r) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  exact high_log T hp ind 0 (ν := law μ r)
    (fun i => (measurePreserving_eval (fun _ : ι => law μ r) i).map_eq)
    (bell_integrable D) (moment μ D hr dim same) sz hx

#print axioms ratio
end
end
end YMCS.Mixed
