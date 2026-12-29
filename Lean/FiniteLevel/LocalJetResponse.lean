import LocalJetPrice
/-!
# The actual signed pair series has a quadratic size gain with both spatial prices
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

def localCost (p : ι → Y) (L : α → Finset Y) (σ : ℝ) (m : α →₀ ℕ) :=
    ‖selection V P j tag v s μ m‖ * Real.exp (σ*spread p L (j 0) m)

omit [DecidableEq α] in
include dim row in
theorem size :
    let c := fun m => ‖jet V P s μ (active j {0,1}) (j 0) m‖
    Summable c ∧ (∑' m, c m) ≤ (P.t / (half P s).u)^2 := by
  obtain ⟨h,b,_⟩ := coefficients (boost V) (half P s) μ dim
    (row_boost V P s row) (half_slack P s) (mark_mem j)
  intro c
  have lo (m) : 0 ≤ c m := norm_nonneg _
  have u (m) : c m ≤ ‖coeff (boost V) (half P s) μ (active j {0,1}) (j 0) m‖ := by
    rw [← jet_norm]
    exact le_mul_of_one_le_left (norm_nonneg _) (one_le_pow₀ (by norm_num))
  have g := Summable.of_nonneg_of_le lo u h
  exact ⟨g,(g.tsum_le_tsum u h).trans b⟩

include dim row hit nn inc diam rate hs hr

theorem pair_cost :
    let c := localCost V P j tag v s μ p L σ
    Summable c ∧ (∑' m, c m) ≤
      Real.exp (-(ρ * dist (p (j 1)) (p (j 0)))) * (P.t / (half P s).u)^2 := by
  intro c
  obtain ⟨e,b⟩ := size V P j s μ dim row
  have r := priced V P j tag v s μ dim row hit nn inc diam rate hs hr
  have w := e.mul_left (Real.exp (-(ρ * dist (p (j 1)) (p (j 0)))))
  have u : ∀ m, 0 ≤ c m := fun _ => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le
  have g := Summable.of_nonneg_of_le u r w
  refine ⟨g,(g.tsum_le_tsum r w).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left b (Real.exp_pos _).le

theorem physical_response :
    let f := selection V P j tag v s μ
    let c := localCost V P j tag v s μ p L σ
    HasSum f (connected (nu ι E (twice P s) μ)
      (density V (twice P s) tag v) (F V (twice P s) tag v 0) (F V (twice P s) tag v 1)) ∧
    Summable c ∧ (∑' m, c m) ≤
      Real.exp (-(ρ * dist (p (j 1)) (p (j 0)))) * (P.t / (half P s).u)^2 := by
  have h : ∀ a, ‖v a‖ ≤ 1 := fun a => (le_mul_of_one_le_right (norm_nonneg _)
    (Real.one_le_exp (mul_nonneg (add_nonneg hs hr) (nn a)))).trans (rate _)
  exact ⟨actual_pair V P j tag v s μ dim row h hit,
    pair_cost V P j tag v s μ dim row hit nn inc diam rate hs hr⟩

#print axioms size
#print axioms pair_cost
#print axioms physical_response

end YMCS.Curvature.Jet
