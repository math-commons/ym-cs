import LocalJetDelete
/-!
# Simultaneous coefficient prices for the coarse support and the two-label separation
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
open YMCS.LocalRoot YMCS.RootError
variable {Y : Type} [DecidableEq Y] [PseudoMetricSpace Y]
  {p : ι → Y} {L : α → Finset Y} {D : α → ℝ} {σ ρ : ℝ}
  (nn : ∀ a, 0 ≤ D a) (inc : ∀ a, ∀ x ∈ V.S a, p x ∈ L a)
  (diam : ∀ a, ∀ y ∈ L a, ∀ z ∈ L a, dist y z ≤ D a)
  (rate : ∀ a, ‖v a‖ * Real.exp ((σ+ρ) * D a) ≤ 1)
  (hs : 0 ≤ σ) (hr : 0 ≤ ρ)
variable [DecidableEq α]

include dim row hit nn inc diam rate hs hr

theorem priced (m : α →₀ ℕ) :
    ‖selection V P j tag v s μ m‖ * Real.exp (σ*spread p L (j 0) m) ≤
    Real.exp (-(ρ*dist (p (j 1)) (p (j 0)))) * ‖jet V P s μ (active j {0,1}) (j 0) m‖ := by
  rw [selection,two]
  split
  · rename_i h
    have k := killed tag v m h.2
    rw [panel,norm_mul,mul_right_comm]
    by_cases z : coeff (boost V) (half P s) μ (active j {0,1}) (j 0) m = 0
    · simp [jet,z]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    by_cases u : power v m = power (dropSecond tag v) m
    · rw [u,k,norm_zero,zero_mul]
      exact (Real.exp_pos _).le
    have g := bridge V j tag v hit nn inc diam
    obtain ⟨x,y⟩ := reach (boost V) (half P s) μ dim (row_boost V P s row)
      (half_slack P s) (j 0) (mark_mem j) g m u z
    have f := YMCS.RootError.reserve (rebate tag v rate) hs hr m u x y
    rwa [k,sub_zero,one_mul] at f
  rw [norm_zero,zero_mul]
  exact mul_nonneg (Real.exp_pos _).le (norm_nonneg _)

#print axioms priced

end YMCS.Curvature.Jet
