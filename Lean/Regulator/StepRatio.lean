import Thermal
import ThreeTerms

/-!
Recover the distance to one in the weighted source algebra from the
deletion estimate on countable families. Apply the three coefficients
at once to the actual Gaussian integral over all positions.
-/

namespace YMCS.StepRatio
open Finset MeasureTheory NormedSpace OrderedExp Monomials OwnerLimit
open scoped Ring

noncomputable section
variable {ι α E R : Type*} [LinearOrder ι] [Fintype ι] [DecidableEq α] [Countable α]
  [NormedAddCommGroup E] [MeasurableSpace E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [BorelSpace E] [MeasurableSpace R] [NormedCommRing R] [NormedAlgebra ℝ R]
  [BorelSpace R] [SecondCountableTopology R] [NormOneClass R] [CompleteSpace R]
  [NormedAlgebra ℚ R] {D : Data ι α E R}

theorem hit (T : Thermal.Mix D)
    (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ}
    (hr : 0 < r) (dim : Module.finrank ℝ E = 3)
    (same : ∀ x ∈ Metric.closedBall (0:E) r, D.Q x = max 1 ‖x‖)
    {x : ι} {A : Finset ι} (hx : x ∈ A) :
    let I := ∫ X, exp (D.sum A X) ∂Conditioned.product μ r
    let J := ∫ X, exp (D.sum (A.erase x) X) ∂Conditioned.product μ r
    IsUnit J ∧ ‖I * J⁻¹ʳ - 1‖ ≤ 1/2 := by
  letI := Conditioned.prob μ hr
  let ν : Measure (ι → E) := Conditioned.product μ r
  letI : IsProbabilityMeasure ν := by
    unfold ν Conditioned.product
    infer_instance
  have ind : Owner.Lists.Independent ν :=
    ProbabilityTheory.iIndepFun_pi (μ := fun _ : ι => Conditioned.law μ r) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  have rows : D.Rows ν := QuadraticSource.rows (Thermal.test T)
    (ν := Conditioned.law μ r)
    (fun i => (measurePreserving_eval (fun _ : ι => Conditioned.law μ r) i).map_eq)
    (Conditioned.bell_integrable D) (Conditioned.moment μ D hr dim same)
  have hs := QuadraticSource.small (Thermal.test T) rows
  have ha : ListLimit.Admits D.lists.S (D.lists.w ν) (D.lists.amplitude ν) (1:ℝ) := by
    simpa only [one_pow] using
      (show ListLimit.Admits D.lists.S (D.lists.w ν) (D.lists.amplitude ν) ((1:ℝ)^2)
       from fun L => D.lists.data ν ind 0 (hs L))
  have e (B : Finset ι) : ListLimit.full D.lists.S (D.lists.amplitude ν) B =
      ∫ X, exp (D.sum B X) ∂ν := by
    simpa only [← D.exponent_eq, exponent, NormedSpace.exp_sum] using
      identify D.lists ν ind 0 hs (actual (assign D.form B))
  have s := (ListLimit.stable ha A).2 x hx
  have t := (ListLimit.stable ha (A.erase x)).1
  rw [e,e] at s
  rw [e] at t
  exact ⟨t,s⟩

open ThreeTerms Coefficients Counters
attribute [local instance] ArrayLog.meas ArrayLog.borelSpace

omit [DecidableEq α] in
theorem all_links {q : ℝ} (hq : 1 ≤ q) :
    letI := ThreeTerms.weight q hq
    ∀ (V : Data ι α E ThreeTerms.R), Thermal.Mix V →
    ∀ (μ : Measure E) [μ.IsAddHaarMeasure] {r : ℝ}, 0 < r →
    Module.finrank ℝ E = 3 →
    (∀ x ∈ Metric.closedBall (0:E) r, V.Q x = max 1 ‖x‖) →
    let I := ∫ X, exp (V.sum univ X) ∂Conditioned.product μ r
    base I ≠ 0 ∧ total I ≠ 0 ∧ ‖slope I‖ ≤ Fintype.card ι/(2*q) ∧
      |error I| ≤ Fintype.card ι/q^2 := by
  classical
  letI := ThreeTerms.weight q hq
  intro V T μ inst r hr dim same
  letI := Conditioned.prob μ hr
  letI : IsProbabilityMeasure (Conditioned.product (ι := ι) μ r) := by
    unfold Conditioned.product
    infer_instance
  let Z (A : Finset ι) := ∫ X, exp (V.sum A X) ∂Conditioned.product μ r
  have zn : Z ∅ = 1 := by
    have z (a : α) : ¬V.S a ⊆ ∅ := by
      obtain ⟨i,hi⟩ := V.some a
      exact fun bad => notMem_empty i (bad (V.sub a hi))
    simp [Z,Data.sum,z]
  exact ThreeTerms.telescope Z hq zn (fun _ _ hx => hit T μ hr dim same hx) univ

end
end YMCS.StepRatio
