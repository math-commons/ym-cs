import StripTest
import StripDiagonal
/-! A common subsequence and a common open gap for a countable list of strip autocorrelations. This does not assert that the chosen matrices are physical word insertions. -/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology
namespace YMCS.Five
open Torus Torus.ShortTrace
namespace Exterior
variable {p r j n : ℕ} {δ ε C t x y R : ℝ} {F : Box}

open LimitRank
namespace Strip
variable {M z s b K : ℝ} {f : ℝ → ℝ} {X : ℕ → ℝ}

variable {d : ℕ} {μ h : ℝ} {g : ℝ → ℝ} {S : Spectrum F}
  {L : ℕ → ℝ} {P : ℕ → MatrixEntries}

open MeasureTheory
variable {τ α B : ℝ} {ν : FiniteMeasure Heat}

theorem Persists.subsequence (a : Persists S L P μ h τ) {φ : ℕ → ℕ} (i : StrictMono φ) :
    Persists S (L ∘ φ) (P ∘ φ) μ h τ := by
  obtain ⟨x,p,w⟩ := a
  exact ⟨x,p,i.tendsto_atTop.eventually w⟩

theorem Control.test_iff (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) (w : Plane S L P μ h (heatMoment ν)) (p : 0 < τ) :
    Persists S L P μ h τ ↔ 0 < (spectral ν : Measure ℝ) (Set.Ioi 0) := by
  constructor
  · rintro ⟨a,b,q⟩
    obtain ⟨B,k,e⟩ := c.damped l r p q
    have i := lt_of_lt_of_le (by positivity : 0 < a^2/(2*B)) (c.positive l r w e b k)
    have f : Set.Ici (μ/2) ⊆ Set.Ioi (0:ℝ) := fun _ j =>
      (half_pos r.speed).trans_le j
    refine lt_of_lt_of_le ?_ (measure_mono f)
    exact pos_iff_ne_zero.mpr (fun e => i.ne' ((measureReal_eq_zero_iff
      (measure_ne_top _ _)).mpr e))
  intro e
  apply c.detect l r w p
  rw [positive_time ν (by positivity : 0 < 2*τ),positive_time ν p]
  exact (spectral_laplace ν).strict p e

structure Limit (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → MatrixEntries)
    (μ h : ℝ) (ν : FiniteMeasure Heat) : Prop where
  allTimes : Plane S L P μ h (heatMoment ν)
  represented : ∀ s : ℝ, 0 < s → Tendsto (fun n => corr S L P μ h n s) atTop
    (𝓝 (∫ x, exp (-s*x) ∂(spectral ν : Measure ℝ)))
  support : ∀ᵐ x ∂(spectral ν : Measure ℝ), 0 ≤ x
  excluded : (spectral ν : Measure ℝ) (Set.Ioo 0 (μ/2)) = 0
  nonzero : ∀ τ : ℝ, 0 < τ →
    (Persists S L P μ h τ ↔ 0 < (spectral ν : Measure ℝ) (Set.Ioi 0))
  quantitative : ∀ α B : ℝ, 0 < α → 0 < B → Excites S L P μ h α B →
    α^2/(2*B) ≤ (spectral ν : Measure ℝ).real (Set.Ici (μ/2))

lemma Control.result (c : Control S L P μ h) (l : Tendsto L atTop atTop)
    (r : Rates F d z μ) (w : Plane S L P μ h (heatMoment ν)) :
    Limit S L P μ h ν := by
  refine ⟨w,?_,(spectral_laplace ν).positive,no_positive_band (c.decays l r w),
    fun _ p => c.test_iff l r w p,fun _ _ a b e => c.positive l r w e a b⟩
  intro s p
  have i := w _ p.le
  rw [positive_time ν p] at i
  exact i

def Common (F : Box) (μ : ℝ) :=
  ∀ (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → ℕ → MatrixEntries) (h : ℕ → ℝ),
  Tendsto L atTop atTop → (∀ i, Control S L (P i) μ (h i)) →
  ∃ (φ : ℕ → ℕ) (ν : ℕ → FiniteMeasure Heat), StrictMono φ ∧
    ∀ i, Limit S (L ∘ φ) (P i ∘ φ) μ (h i) (ν i)

theorem countable_result (a : Result F r) : ∃ μ : ℝ, 0 < μ ∧ Common F μ := by
  obtain ⟨d,z,μ,_,q⟩ := get_rates a
  refine ⟨μ,q.speed,?_⟩
  intro S L P h l c
  obtain ⟨φ,ν,i,w⟩ := select_all q l P h c
  exact ⟨φ,ν,i,fun j => ((c j).subsequence i).result (l.comp i.tendsto_atTop) q (w j)⟩

end Strip

end Exterior
end YMCS.Five
end
