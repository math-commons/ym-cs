import StripCutWordFree
/-! Diagonal selection in volume, retaining all entries at every real time. The zero-gap and strictly gapped routes use the same selection statement. -/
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
namespace Words
open Mixed
open MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder Classical
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ}
    {d : ℕ → ℕ} {σ : ℕ → ℕ → ℕ}
    {P : ℕ → ℕ → MatrixEntries} {Z : ℕ → ℝ → Mixed.Table} {E : ℝ → Mixed.Table}
variable {S : Spectrum F} {ρ : FiniteMeasure ℝ}
variable {Q : ℕ → MatrixEntries} {V : Mixed.Table} {τ : ℕ → ℝ} {ι : ℕ → ℕ}
variable {U : Families α R L d}

variable {D : ℕ → ℕ → ℕ} {H : ℕ → ℝ} {W₁ : ∀ j, Families α R L (D j)}

lemma WordSeries.sub (w : WordSeries S L k μ h P Z) (φ : ℕ → ℕ) :
    WordSeries S (L ∘ φ) k μ h (P ∘ φ) (Z ∘ φ) :=
  ⟨fun i => w.bound (φ i),fun i => w.gram (φ i),fun i => w.formula (φ i)⟩

def Route (F : Box) (μ b : ℝ) := b = 0 ∨ b = μ ∧ Common F μ

lemma WordSeries.extract (w : WordSeries S L k μ h P Z) (y : UnitDiagonal Z L h)
    (l : Tendsto L atTop atTop) (m : 0 < μ) (q : Route F μ b) (t : Pick) :
    ∃ u : Pick, ∃ E, Outer Z (t.val ∘ u.val) E := by
  have r := w.sub t.val
  have f := l.comp t.property.tendsto_atTop
  rcases q with a|⟨_,v⟩
  · obtain ⟨φ,E,s,o⟩ := r.free_outer f (fun i => y (t.val i)) m
    exact ⟨⟨φ,s⟩,E,o⟩
  obtain ⟨φ,E,s,o⟩ := r.outer f v
  exact ⟨⟨φ,s⟩,E,o⟩

lemma WordSeries.law (w : WordSeries S L k μ h P Z) (y : UnitDiagonal Z L h)
    (l : Tendsto L atTop atTop) (m : 0 < μ) (q : Route F μ b)
    (s : StrictMono φ) (o : Outer Z φ E) : Spectral E b := by
  rcases q with rfl|⟨rfl,v⟩
  · exact w.free_spectral o l s y m
  exact w.spectral o l s v

lemma common_outer {Z : ℕ → ℕ → ℝ → Mixed.Table}
    (v : ∀ j (t : Pick), ∃ u : Pick, ∃ E, Outer (Z j) (t.val ∘ u.val) E) :
    ∃ φ, StrictMono φ ∧ ∀ j, ∃ E, Outer (Z j) φ E := by
  obtain ⟨φ,s,w⟩ := refine_all (fun j ψ => ∃ E, Outer (Z j) ψ E) v
  refine ⟨φ,s,fun j => ?_⟩
  obtain ⟨ψ,⟨E,o⟩,a⟩ := w j
  refine ⟨E,fun b p i r => ?_⟩
  exact later_tendsto a (fun n => Z j n b i r) (o b p i r)

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
