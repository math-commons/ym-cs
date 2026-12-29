import LevelBendJac
/-!
# Simultaneous compact complex translation on a product of real mode balls
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Bend
open YMCS.Contour
variable {ι E F : Type} [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℂ F]
    {i : ι} {K : Set E} {p : ι → Shift E F} {A : (ι → F) → ℂ}
    {s : Finset ι} {x : ι → E}
variable [Fintype ι] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [μ.IsAddHaarMeasure]
theorem move_one (m : ∀ i, (p i).K = K) (h : ∀ z ∈ sweep p K, AnalyticAt ℂ A z)
    (hi : i ∉ s) :
    ∫ x in box ι K, density p A (insert i s) x ∂Measure.pi (fun _ => μ) =
      ∫ x in box ι K, density p A s x ∂Measure.pi (fun _ => μ) := by
  apply step ((m i) ▸ (p i).compact) i (continuous_density _ h) (continuous_density _ h)
  intro x hx
  obtain ⟨d,eq⟩ := regular h s i (m i) x hx
  have e := d.compact_shift μ
  rw [m i,eq] at e
  simp only [density_after _ _ _ _ hi,density_before _ _ _ _ hi,integral_mul_const]
  exact congrArg (· * jac p s x) (by simpa [Shift.motion] using e)

theorem integral (m : ∀ i, (p i).K = K) (h : ∀ z ∈ sweep p K, AnalyticAt ℂ A z)
    (s : Finset ι) :
    ∫ x in box ι K, density p A s x ∂Measure.pi (fun _ => μ) =
      ∫ x in box ι K, A (fun i => (p i).embed (x i)) ∂Measure.pi (fun _ => μ) := by
  induction s using Finset.induction_on with
  | empty =>
    have q (x : ι → E) : point p ∅ x = fun i => (p i).embed (x i) := by funext i; simp [point]
    simp [density,q,jac]
  | @insert j s hi ih => exact (move_one μ m h hi).trans ih

theorem all_modes (m : ∀ i, (p i).K = K) (h : ∀ z ∈ sweep p K, AnalyticAt ℂ A z) :
    ∫ x in box ι K, A (fun i => (p i).motion 1 (x i)) * (∏ i, (1+(p i).slope (x i)))
      ∂Measure.pi (fun _ => μ) =
    ∫ x in box ι K, A (fun i => (p i).embed (x i)) ∂Measure.pi (fun _ => μ) := by
  have q (x : ι → E) : point p univ x = fun i => (p i).motion 1 (x i) := by funext i; simp [point]
  simpa [density,q,jac] using integral μ m h univ

#print axioms move_one
#print axioms all_modes

end Bend

end YMCS.Level.PureGuard
