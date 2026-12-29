import LocalJetPair
/-!
# Identifying the weighted logarithm with the true two-mark signed update
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Jet

open YMCS.Vertices YMCS.CountableRows YMCS.Occurrence YMCS.TagMoment YMCS.TagStep
open YMCS.MarkedIntegral YMCS.Marked.Rows MeasureTheory
variable {ι α E : Type} [NormedAddCommGroup E] [MeasurableSpace E]
variable (V : Input ι α E ℂ) (P : Parameters) (j : Fin 2 ↪ ι)
  (tag : α → Option (Fin 2)) (v : α → ℂ)

variable [LinearOrder ι] [Fintype ι] (s : Spare P)
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [Countable α]
  (μ : Measure E) [μ.IsAddHaarMeasure]
  (dim : Module.finrank ℝ E = 3) (row : Row V (twice P s)) (hv : ∀ a, ‖v a‖ ≤ 1)
  (hit : Support V j tag)

def panel (m : α →₀ ℕ) : ℂ :=
  power v m * jet V P s μ (active j {0,1}) (j 0) m

def selection := two (tally tag 0) (tally tag 1) (panel V P j v s μ)

lemma mark_mem : j 0 ∈ active j {0,1} :=
  (at_tag _ _ _).mpr (mem_insert_self _ _)

include dim row hv in
theorem panel_abs : Summable (fun m => ‖panel V P j v s μ m‖) := by
  have w := (weighted V P s μ dim row (mark_mem j)).1
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => ?_) w
  rw [panel,norm_mul]
  exact mul_le_mul_of_nonneg_right (((character v hv).le m).trans
    (one_le_pow₀ (by norm_num))) (norm_nonneg _)

include dim row hv hit in
theorem actual_pair :
    HasSum (selection V P j tag v s μ) (connected (nu ι E (twice P s) μ)
      (density V (twice P s) tag v) (F V (twice P s) tag v 0) (F V (twice P s) tag v 1)) := by
  have k := realized V P s μ dim row (mark_mem j)
  have e (y : ℂ) (u : ‖y‖ ≤ 1) : (∫ X, weightB (density V (twice P s) tag v)
      (F V (twice P s) tag v 1) y X ∂nu ι E (twice P s) μ) ≠ 0 := by
    rw [← right_only V _ j tag v row hv hit μ 0]
    exact (k _ (knob_rate tag v hv (by simp) u)).2.1
  have h : Integrable (density V (twice P s) tag v) (nu ι E (twice P s) μ) := by
    by_contra bad
    have d := e 0 (by simp)
    simp only [weightB,zero_mul,Complex.exp_zero,mul_one,integral_undef bad,ne_eq,not_true_eq_false] at d
  refine tagged_covariance _ _ _ h (finite V _ tag v row hv (some 0))
    (finite V _ tag v row hv (some 1)) e (panel_abs V P j v s μ dim row hv) ?_
  intro y hy z hz
  have d := (k _ (knob_rate tag v hv hz hy)).2.2
  rw [both V _ j tag v row hv hit μ,right_only V _ j tag v row hv hit μ] at d
  simpa only [tally_power,panel,mul_assoc] using d

#print axioms mark_mem
#print axioms panel_abs
#print axioms actual_pair

end YMCS.Curvature.Jet
