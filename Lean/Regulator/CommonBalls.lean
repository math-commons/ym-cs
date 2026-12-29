import AnalyticPrefix
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {hr : 0 ≤ r}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Comparison
variable {T : Axis → Series Axis}

open MeasureTheory
open Forest (LawIndex component Profile)
variable {δ ε m H : ℝ} {u : Sequence l τ hr m t}
  {N : Shape} {β₀ : ℝ} {k : ℤ} {cuts : ℕ → ℝ}
  {n : ℕ} {E : Branch l M β τ A} {J : Laws (fine l M)}

variable {j : ℕ}
    {C₁ : Schur.Cov M} {A₁ : Field M → ℝ} {I₁ J₁ : Laws M} {T₁ : Profile M}


lemma noise_square (l : ℕ+) (p : 0 < β) (j : ℕ) :
    noiseAt l β j ^ 2 = (l.val:ℝ)^(j+1)/β := by
  rw [noiseAt,Real.sq_sqrt (by positivity),pow_succ]
  field_simp

theorem enough (l : ℕ+) {R : ℝ} (z : 0 < δ) (p : 0 < β)
    (a : 1 ≤ R) (b : R^2*(l.val:ℝ)^n ≤ β*δ^2) (le : j < n) :
    R * noiseAt l β j ≤ δ := by
  have hl : 1 ≤ (l.val:ℝ) := by exact_mod_cast l.property
  have h := pow_le_pow_right₀ hl (show j+1 ≤ n from le)
  have u := (mul_le_mul_of_nonneg_left h (sq_nonneg R)).trans b
  apply (sq_le_sq₀ (mul_nonneg (zero_le_one.trans a) (noise_pos l p _).le) z.le).mp
  rw [mul_pow,noise_square l p,← mul_div_assoc,div_le_iff₀ p,mul_comm (δ^2)]
  exact u

/-- All physical high domains can have exactly the same radius in the
whitened variables. This choice also gives a common angular upper bound. -/
theorem fixed_balls (l : ℕ+) {R : ℝ} (z : 0 < δ) (p : 0 < β)
    (a : 1 ≤ R) (b : R^2*(l.val:ℝ)^n ≤ β*δ^2) :
    let cuts := fun j => R * noiseAt l β j
    permitted l β cuts n δ ∧ ∀ j, cuts j / noiseAt l β j = R :=
  ⟨fun j le => ⟨le_mul_of_one_le_left (noise_pos l p j).le a,enough l z p a b le⟩,
    fun j => mul_div_cancel_right₀ _ (noise_pos l p j).ne'⟩

theorem fixed_cut (l : ℕ+) (z : 0 < δ) (p : 0 < β) (b : (l.val:ℝ)^n ≤ β*δ^2) :
    permitted l β (fun _ => δ) n δ := by
  have e : (1:ℝ)^2*(l.val:ℝ)^n ≤ β*δ^2 := by simpa
  exact fun j le => ⟨by simpa using enough l z p le_rfl e le,le_rfl⟩

end
end YMCS.Torus.Vacuum.Slice.Continuation
