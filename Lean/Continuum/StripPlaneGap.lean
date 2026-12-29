import StripIdentification
/-! Conditional gap in every matching representation on a dense list. The match requires only the positive integer times on the selected sequence. -/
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


open MeasureTheory

def Reconstructs (F : Box) (μ : ℝ) :=
  ∀ (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → ℕ → MatrixEntries) (h : ℕ → ℝ),
  Tendsto L atTop atTop → (∀ i, Control S L (P i) μ (h i)) →
  ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∀ (H : Type*) [TopologicalSpace H] (u : ℕ → H) (G : H → ℝ → ℝ) (ρ : H → FiniteMeasure ℝ),
    DenseRange u → (∀ n : ℕ, Continuous (fun x => G x (n+1))) →
    (∀ x, Laplace (ρ x : Measure ℝ) (G x)) →
    (∀ i (n : ℕ), Tendsto (fun j => corr S L (P i) μ (h i) (φ j) (n+1))
      atTop (𝓝 (G (u i) (n+1)))) →
    (∀ x, (ρ x : Measure ℝ) (Set.Ioo 0 (μ/2)) = 0) ∧
    (∀ i (s : ℝ), 0 < s → (Persists S (L ∘ φ) (P i ∘ φ) μ (h i) s ↔
      0 < (ρ (u i) : Measure ℝ) (Set.Ioi 0)))

theorem plane_gap (a : Result F r) : ∃ μ : ℝ, 0 < μ ∧ Reconstructs F μ := by
  obtain ⟨μ,p,w⟩ := countable_result a
  refine ⟨μ,p,?_⟩
  intro S L P h t c
  obtain ⟨φ,ν,i,f⟩ := w S L P h t c
  refine ⟨φ,i,?_⟩
  intro H inst u G ρ den b q e
  exact ⟨fun x => transfer_dense den b f e x (q x),
    fun j _ d => transfer_signal (f j) (e j) (q _) d⟩

end Strip

end Exterior
end YMCS.Five
end
