import JetWordCollapse
/-!
# Fixed-order estimate for the signed rooted logarithm

The Taylor radius in the result only uses the incoming row bound and
its coefficient radius. In particular it does not depend on the
number of vertices, the box or the Gaussian truncation.
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset ProbabilityTheory
namespace YMCS.Curvature.WordBound
open Vertices CountableRows Occurrence Conditioned Monomials

def price (P : Parameters) (d : ℕ) := 98304 * loss d * P.C / P.r

theorem price_pos (P : Parameters) (d : ℕ) : 0 < price P d := by
  have c := zero_lt_one.trans_le P.hc
  have h := zero_lt_one.trans_le (loss_one d)
  exact div_pos (by positivity) P.rp

lemma tune (P : Parameters) (d : ℕ) (cap : P.C*P.δ/P.r ≤ 1/8) :
    ∃ u z : ℝ, (price P d * P.t)⁻¹ * (P.t/P.u * (P.u/P.r)) = u ∧
      P.δ/P.r ≤ z ∧ 4*loss d*u ≤ z ∧ P.C*z ≤ 1/8 ∧ P.C*u ≤ 1/98304 := by
  have c := zero_lt_one.trans_le P.hc
  have h := zero_lt_one.trans_le (loss_one d)
  have r := P.rp
  have t := P.tp
  have y := t.trans_le P.tu
  refine ⟨1/(98304 * loss d * P.C),1/(8*P.C),?_,?_,?_,?_,?_⟩
  · unfold price
    field_simp
  · field_simp at cap ⊢
    linarith
  · field_simp
    norm_num
  · exact le_of_eq (by field_simp)
  · field_simp
    linarith [loss_one d]

variable {ι α E : Type} [LinearOrder ι] [Fintype ι] [NormedAddCommGroup E]
  [MeasurableSpace E] [BorelSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Countable α] (V : Input ι α E ℂ) (P : Parameters) (μ : Measure E)
  [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3) (row : Row V P)
  {B : Finset ι} {x : ι} (hx : x ∈ B)

include dim row hx

set_option maxHeartbeats 1000000 in
theorem budget (cap : P.C*P.δ/P.r ≤ 1/8) {d : ℕ} (hd : 1 ≤ d)
    (hb : 1 ≤ (price P d * P.t)⁻¹) :
    ∃ c : Index α → ℂ, Summable (fun i => ‖c i‖) ∧ (∑' i, ‖c i‖) ≤ 1 ∧
      ∀ u : α → ℂ, (∀ a, ‖u a‖ ≤ 1) →
      HasSum (fun i => power (signals V.p (price P d * P.t)⁻¹ d u) i * c i)
        (Complex.log (actual V P μ B u / actual V P μ (B.erase x) u)) := by
  classical
  let D := V.family P (fixed V P row)
  let T := V.familyTest P (fixed V P row) row
  have hr := div_pos (P.tp.trans_le P.td) P.tp
  letI := prob μ hr
  letI : IsProbabilityMeasure (product (ι:=ι) μ (P.δ/P.t)) := by unfold product; infer_instance
  have ind : Owner.Lists.Independent (product (ι:=ι) μ (P.δ/P.t)) :=
    iIndepFun_pi (μ := fun _ : ι => law μ (P.δ/P.t)) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have q : ∀ y ∈ Metric.closedBall (0:E) (P.δ/P.t), D.Q y = max 1 ‖y‖ := by
    intro y hy
    change Input.Q P y = _
    rw [Input.Q,Input.clip,if_pos (by simpa [Metric.mem_closedBall] using hy)]
  obtain ⟨u,z,a,c,e,f,g⟩ := tune P d cap
  have l := small T hd hb (u:=u) (z:=z) a c e f
    (fun i => (measurePreserving_eval (fun _ : ι => law μ (P.δ/P.t)) i).map_eq)
    (bell_integrable D) (Conditioned.moment μ D hr dim q) g
  exact signed_log D d hb _ ind 0 l hx

#print axioms budget
end YMCS.Curvature.WordBound
end
