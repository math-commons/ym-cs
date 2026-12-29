import StripCutMixFreeDiagonal
import StripCutMixResult
/-! Use row and column control to obtain reflection-positive two-point limits with nonnegative spectrum. The gap parameter in the conclusion is zero. -/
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
variable {Q : ℕ → MatrixEntries} {V : Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}

def AllLive (S : Spectrum F) (L : ℕ → ℝ) (P : ℕ → ℕ → MatrixEntries) :=
  ∀ i j, Live (states S L i) (P i j) 1

lemma AllLive.controlled (h : AllLive S L P) (k : ℤ) (D : Finset ℕ) (z : ℕ → ℂ) :
    Controlled S L (direction k P D z) :=
  ⟨cost D (orient k ∘ z),fun i => live_mix (h i) _ _⟩

theorem Expansion.free_outer (w : Expansion S L k μ P Z) (l : Tendsto L atTop atTop)
    (a : AllLive S L P) (m : 0 < μ) :
    ∃ φ E, StrictMono φ ∧ Outer Z φ E := by
  obtain ⟨φ,ν,s,c⟩ := select_controlled m l (fun n => direction k P (tests n) (vector n))
    (fun n => a.controlled _ _ _)
  refine ⟨φ,fun b => decode (fun n => (heatMoment (ν n) b : ℂ)),s,?_⟩
  intro b v
  exact decode_limit (B := fun n => Z (φ n) b) (fun n =>
    w.transfer l s (tests n) (vector n) v (c n b v.le))

theorem Outer.free_spectral (o : Outer Z φ E) (w : Expansion S L k μ P Z)
    (l : Tendsto L atTop atTop) (s : StrictMono φ) (a : AllLive S L P) (m : 0 < μ) :
    Spectral E 0 := by
  intro D z
  obtain ⟨ν,ψ,u,c⟩ := ((a.controlled k D z).sub φ).select (l.comp s.tendsto_atTop) m
  refine ⟨Strip.spectral ν,(spectral_laplace ν).positive,by simp,?_⟩
  intro b v
  have y := (form_limit D z (o b v)).comp u.tendsto_atTop
  have t := c b v.le
  rw [positive_time ν v] at t
  exact tendsto_nhds_unique y (w.transfer l (s.comp u) D z v t)

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
