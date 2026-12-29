import LoopTimeAuxCCWindowExact
/-!
# Slow schedules that match every fixed positive-time profile
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

namespace Aux
open YMCS.TimeCycle
variable [DecidableEq I] [DecidableEq J] {n : ℕ}

open Beam
open scoped Polynomial BoundedContinuousFunction

variable {μ ν : FiniteMeasure Band}

variable {m : ℕ → ℕ} {a : ℕ → ℝ} (B : ∀ i, Cube (m i)) {φ : ℕ → ℕ}
    {τ : Beam.Label → FiniteMeasure Band}

lemma slow_schedule (P : ℕ → ℕ → Prop) (h : ∀ s, ∀ᶠ i in atTop, P i s) :
    ∃ g : ℕ → ℕ, Tendsto g atTop atTop ∧ ∀ᶠ i in atTop, P i (g i) := by
  refine ⟨fun i => Nat.findGreatest (P i) i,tendsto_atTop.mpr (fun s => ?_),?_⟩
  · filter_upwards [h s,eventually_ge_atTop s] with i a d
    exact Nat.le_findGreatest d a
  filter_upwards [h 0] with i a
  exact Nat.findGreatest_spec (Nat.zero_le _) a

lemma dates_grow (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) {t : ℝ} (p : 0 < t) :
    Tendsto (fun i => (Beam.date (m i) (a i) t).val) atTop atTop := by
  refine tendsto_atTop.mpr fun r => ?_
  have h := u.mul_const (r:ℝ)
  rw [zero_mul] at h
  filter_upwards [h.eventually (ge_mem_nhds (show 0 < t/2 by positivity)),
    (Beam.rounded b u w p).eventually (le_mem_nhds (show t/2 < t by linarith))] with i f k
  exact Nat.cast_le.mp (le_of_mul_le_mul_left (le_trans f k) (b i))

def neat (c : Cube n) (a t : ℝ) (τ : Beam.Label → FiniteMeasure Band) (s : ℕ) :=
  s ≤ (Beam.date n a t).val ∧ a * (Beam.date n a t).val ≤ t ∧
    ∀ y, dist ((c.pick y).arc (Beam.date n a t)) (heat (τ y) t) < t

lemma matched_dates (z : Beam.Joint B a φ τ) (b : ∀ i, 0 < a i) (u : Tendsto a atTop (𝓝 0))
    (w : Tendsto (fun i => a i * m i) atTop atTop) {t : ℝ} (p : 0 < t) (s : ℕ) :
    ∀ᶠ i in atTop, neat (B (φ i)) (a (φ i)) t τ s := by
  have d := z.increasing.tendsto_atTop
  have v y := Metric.tendsto_nhds.mp (z.rounded_limit B b u w y p) t p
  filter_upwards [((dates_grow b u w p).comp d).eventually (eventually_ge_atTop s),
    (w.comp d).eventually (eventually_ge_atTop t),eventually_all.mpr v] with i f k g
  exact ⟨f,(Beam.steps (b (φ i)) p k).2,g⟩

end Aux
end Charge

#print axioms Charge.Aux.slow_schedule
#print axioms Charge.Aux.dates_grow
#print axioms Charge.Aux.matched_dates

end YMCS.Torus.WilsonLoop.Time
