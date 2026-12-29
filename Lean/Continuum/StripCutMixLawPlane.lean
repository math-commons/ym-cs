import StripCutMixOuter
/-! Every finite complex superposition has a finite positive Laplace measure with the same forbidden band. No further choice of physical subsequence is needed. -/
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

namespace Cutoff
variable {W : ℕ → ℕ → ℝ} {φ ψ : ℕ → ℕ} {a : ℝ} {u v : ℕ → ℝ} {μ h : ℝ} {Y : ℕ → ℝ}
namespace Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Table} {E : ℝ → Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}

structure RepresentsForm (E : ℝ → Table) (μ : ℝ) (D : Finset ℕ) (z : ℕ → ℂ)
    (ρ : FiniteMeasure ℝ) : Prop where
  support : ∀ᵐ x ∂(ρ : Measure ℝ), 0 ≤ x
  gap : (ρ : Measure ℝ) (Set.Ioo 0 (μ/2)) = 0
  value : ∀ b : ℝ, 0 < b → form D z (E b) = (transform ρ b : ℂ)

def Spectral (E : ℝ → Table) (μ : ℝ) :=
  ∀ (D : Finset ℕ) (z : ℕ → ℂ), ∃ ρ, RepresentsForm E μ D z ρ

lemma RepresentsForm.laplace {D : Finset ℕ} {z : ℕ → ℂ} (r : RepresentsForm E μ D z ρ) :
    Laplace (ρ : Measure ℝ) (transform ρ) := ⟨r.support,fun _ _ => rfl⟩

theorem Outer.spectral (o : Outer Z φ E) (w : Expansion S L k μ P Z)
    (l : Tendsto L atTop atTop) (s : StrictMono φ) (f : Common F μ) :
    Spectral E μ := by
  intro D z
  obtain ⟨ψ,ν,u,c⟩ := f S (L ∘ φ) (fun _ => direction k P D z ∘ φ) (fun _ => 0)
    (l.comp s.tendsto_atTop) (fun _ => (w.columns D z).subsequence s)
  refine ⟨Strip.spectral (ν 0),(c 0).support,(c 0).excluded,?_⟩
  intro b v
  have a := (form_limit D z (o b v)).comp u.tendsto_atTop
  exact tendsto_nhds_unique a (w.transfer l (s.comp u) D z v ((c 0).represented b v))

structure Iteration (g : ℝ) (k : ℤ) (U : FamilyTests α R L) (μ : ℝ) (σ : ℕ → ℕ → ℕ)
    (φ : ℕ → ℕ) (Z : ℕ → ℝ → Table) (E : ℝ → Table) : Prop where
  mesh : ∀ i, StrictMono (σ i)
  volume : StrictMono φ
  inner : Inner g k U σ Z
  outer : Outer Z φ E
  gram : ∀ b : ℝ, 0 < b → (Matrix.of (E b)).PosSemidef
  spectral : Spectral E μ

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
