import GibbsNormalize
import GibbsCapped
set_option autoImplicit false
open MeasureTheory Metric Real Filter Finset
open scoped Topology Classical
noncomputable section
namespace YMCS.Gibbs
open Function Conditioned
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] {R : ℝ}
    {P h : (I → E) → ℝ}

abbrev bank (μ : Measure E) (ρ : I → ℝ) : Measure (I → E) :=
  Measure.pi fun i => law μ (ρ i)

omit [DecidableEq I] in
lemma bank_prob (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : I → ℝ}
    (q : ∀ i, 0 < ρ i) : IsProbabilityMeasure (bank μ ρ) := by
  haveI : ∀ i, IsProbabilityMeasure (law μ (ρ i)) := fun i => prob μ (q i)
  unfold bank
  infer_instance

omit [DecidableEq I] in
lemma bank_window (μ : Measure E) [μ.IsAddHaarMeasure] {ρ : I → ℝ}
    (q : ∀ i, 0 < ρ i) (l : ∀ i, ρ i ≤ R) :
    Window (bank μ ρ) (box I R) := by
  haveI : ∀ i, IsProbabilityMeasure (law μ (ρ i)) := fun i => prob μ (q i)
  refine ⟨isCompact_pi_infinite fun _ => (single μ R).compact,?_⟩
  change ∀ᵐ x ∂bank μ ρ, ∀ i : I, x i ∈ closedBall (0:E) R
  rw [ae_all_iff]
  intro i
  exact (measurePreserving_eval (fun i => law μ (ρ i)) i).quasiMeasurePreserving.ae
    ((single μ (ρ i)).full.mono fun _ h => closedBall_subset_closedBall (l i) h)

lemma bank_split (μ : Measure E) [μ.IsAddHaarMeasure] {ρ σ : I → ℝ}
    (q : ∀ i, 0 < ρ i) (p : ∀ i, 0 < σ i) (l : ∀ i, σ i ≤ R)
    (c : Continuous P) (i : I) (e : ∀ j, j ≠ i → σ j = ρ j) :
    part (bank μ σ) P =
      ∫ x, part (law μ (σ i)) (sectionAt P i x) ∂bank μ ρ := by
  haveI : ∀ i, IsProbabilityMeasure (law μ (ρ i)) := fun i => prob μ (q i)
  haveI : ∀ i, IsProbabilityMeasure (law μ (σ i)) := fun i => prob μ (p i)
  letI := bank_prob μ p
  exact resample (fun j => law μ (ρ j)) (law μ (σ i)) i (fun j => law μ (σ j))
    rfl (fun j n => congrArg (law μ) (e j n)) ((bank_window μ p l).int c.rexp)

lemma bank_compare (μ : Measure E) [μ.IsAddHaarMeasure] (dim : Module.finrank ℝ E = 3)
    (c : Continuous P) (b : Lip R P (fun _ => R/32))
    {ρ σ : I → ℝ} (q : ∀ i, 0 < ρ i) (p : ∀ i, 0 < σ i)
    (l : ∀ i, ρ i ≤ R) (u : ∀ i, σ i ≤ R)
    (i : I) (e : ∀ j, j ≠ i → σ j = ρ j) (eq : ρ i = R) (z : R/2 ≤ σ i) :
    |log (part (bank μ ρ) P) - log (part (bank μ σ) P)| ≤ 128/R^2 := by
  letI := FiniteDimensional.proper ℝ E
  letI := bank_prob μ q
  letI := bank_prob μ p
  have w := bank_window μ q l
  apply Ratio.logs _ (w.pos c) ((bank_window μ p u).pos c)
  rw [bank_split μ q p u c i e,bank_split μ q q l c i (fun _ _ => rfl),eq]
  have r : 0 < R := eq ▸ q i
  have a (x) (hx : x ∈ box I R) := normalize μ dim (section_cont c i x)
    (s := σ i) (b := fun _ hy _ hz => b.two hx i hy hz) r z (u i)
  have it {s : ℝ} (h : 0 < s) :
      Integrable (fun x => part (law μ s) (sectionAt P i x)) (bank μ ρ) := by
    letI := prob μ h
    refine w.int ((single μ s).cont ?_)
    exact (c.comp (continuous_update i)).rexp
  rw [Ratio,← integral_const_mul,← integral_const_mul]
  exact ⟨integral_mono_ae (it r) ((it (p i)).const_mul _) (w.full.mono fun x hx => (a x hx).1),
    integral_mono_ae (it (p i)) ((it r).const_mul _) (w.full.mono fun x hx => (a x hx).2)⟩

end YMCS.Gibbs
end
