import LoopMarkedMoment

/-!
# The exact second-order cumulant of the clipped logarithm for arbitrary disk weights
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked.High
open YMCS.Vertices YMCS.CountableRows YMCS.AbsoluteSeries YMCS.Occurrence
open scoped YMCS.AbsoluteSeries

open YMCS.Curvature.Jet
variable {α ι E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
    (V : Input ι α E ℂ) (P : Parameters)
    (m : α →₀ ℕ) (w : α → ℝ) (hw : ∀ i, 0 ≤ w i)

variable (v : α → ℂ) (hv : ∀ i, ‖v i‖ ≤ 1)
variable [LinearOrder ι] [Fintype ι] [Countable α] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (dim : Module.finrank ℝ E = 3) (row : Row V P)
    {B : Finset ι} {x : ι} (hx : x ∈ B)


def low (B : Finset ι) (x : ι) := moment V P v μ B - moment V P v μ (B.erase x)

include dim row hx hv

theorem order_two :
    HasSum (fun i => if highOrder V i = 2 then power v i * coeff V P μ B x i else 0)
      (low V P v μ B x) := by
  obtain ⟨i,j,k,_⟩ := YMCS.CountableRows.ratio (label V) P μ dim (Occurrence.retain V P row) hx
  obtain ⟨a,b⟩ := mass_begin V P v hv μ row _ i
  obtain ⟨c,d⟩ := mass_begin V P v hv μ row _ j
  have h := logarithm_two _ _ (order_add V) _ _ j k a b c d
  rw [(second_moment V P v hv μ row _ i).2,(second_moment V P v hv μ row _ j).2] at h
  unfold low
  rw [← h]
  exact has_mode (highOrder V) (character v hv) 2 _

theorem order_empty :
    HasSum (fun i => if highOrder V i = 0 then power v i * coeff V P μ B x i else 0) 0 := by
  obtain ⟨i,j,k,_⟩ := YMCS.CountableRows.ratio (label V) P μ dim (Occurrence.retain V P row) hx
  obtain ⟨a,b⟩ := mass_begin V P v hv μ row _ i
  obtain ⟨c,d⟩ := mass_begin V P v hv μ row _ j
  obtain ⟨y,z,_⟩ := sample_quotient _ _ (order_add V) _ _ j a b c d
  have f := (sample_log _ _ 0 (order_add V) _ k y z (by norm_num)).trans y
  rw (occs := .pos [2]) [← f]
  exact has_mode (highOrder V) (character v hv) 0 _

theorem through_three (sl : P.t < P.u) :
    HasSum (fun i => if highOrder V i < 4 then power v i * coeff V P μ B x i else 0)
      (low V P v μ B x) := by
  have f := (order_empty V P v hv μ dim row hx).add (order_two V P v hv μ dim row hx)
  rw [zero_add] at f
  refine f.congr_fun ?_
  intro i
  by_cases h : highOrder V i < 4
  · rw [if_pos h]
    by_cases a : highOrder V i = 0
    · simp [a]
    by_cases b : highOrder V i = 2
    · simp [b]
    have z : Odd (highOrder V i) := by
      rcases (show highOrder V i = 1 ∨ highOrder V i = 3 by omega) with y|y
      · exact ⟨0,y⟩
      exact ⟨1,y⟩
    simp [coeff_odd V P i μ dim row hx sl z]
  simp [h,show highOrder V i ≠ 0 by omega,show highOrder V i ≠ 2 by omega]

#print axioms order_two
#print axioms order_empty
#print axioms through_three
end YMCS.Torus.WilsonLoop.Marked.High
