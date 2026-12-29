import LoopMarkedSampleLog

/-!
# Exact source of one prescribed high order, before integration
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

lemma order_zero : highOrder V 0 = 0 := by simp [highOrder]

variable [LinearOrder ι]

def band (B : Finset ι) (n : ℕ) (X : ι → E) :=
  ∑' a, if V.p a = n then (if V.S a ⊆ B then v a * V.term P X a else 0) else 0

lemma band_zero (B : Finset ι) (X : ι → E) : band V P v B 0 X = 0 := by
  simp [band,show ∀ a, V.p a ≠ 0 from fun a => Nat.ne_of_gt (V.pos a)]

lemma band_odd (B : Finset ι) (X : ι → E) :
    band V P v B 1 (-X) = -band V P v B 1 X := by
  rw [band,band,← tsum_neg]
  apply tsum_congr
  intro a
  by_cases t : V.p a = 1
  · by_cases h : V.S a ⊆ B <;> simp [h,t,V.term_odd P a t]
  simp [t]

omit [LinearOrder ι] in
lemma sample_source (X : ι → E) (a : α) (n : ℕ) :
    sample (highOrder V) (character v hv) n ((label V).term P X a) =
      if V.p a = n then v a * V.term P X a else 0 := by
  simp only [Input.term,label,map_smul,sample_atom,order_unit,point,mul_smul_comm]
  split
  · rfl
  rw [smul_zero]

variable [Fintype ι] (row : Row V P)
include row

lemma sample_source_sum (B : Finset ι) (n : ℕ) (X : ι → E) :
    HasSum (fun a => if V.p a = n then (if V.S a ⊆ B then v a * V.term P X a else 0) else 0)
      (sample (highOrder V) (character v hv) n (raw V P B X)) := by
  refine ((sample (highOrder V) (character v hv) n).hasSum (sum_raw V P row B X)).congr_fun ?_
  intro a
  by_cases h : V.S a ⊆ B <;> simp [part,h,sample_source]

lemma sample_band (B : Finset ι) (n : ℕ) (X : ι → E) :
    sample (highOrder V) (character v hv) n (raw V P B X) = band V P v B n X :=
  (sample_source_sum V P v hv row B n X).tsum_eq.symm

#print axioms order_zero
#print axioms band_zero
#print axioms band_odd
#print axioms sample_source
#print axioms sample_source_sum
#print axioms sample_band
end YMCS.Torus.WilsonLoop.Marked.High
