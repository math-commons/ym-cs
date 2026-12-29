import StripCutWordReflect
import StripCutMixFreeOuter
/-! The same free separation b is sampled at all large volumes. Each volume has one mesh subsequence for all words and every real free separation. -/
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

abbrev Families (α : ℕ → ℝ) (R : ℝ) (L : ℕ → ℝ) (d : ℕ → ℕ) :=
  ℕ → ∀ i, Probes α R (L i) (L i) d

def sampled (g : ℝ) (k : ℤ) (U : Families α R L d) (h : ℝ) (i : ℕ) (b : ℝ) (n : ℕ) :=
  measurements g k (fun j => U j i) n (ticksAt α R (L i-2*h-b) n - 1)
    (ticksAt α R b n - 1)

def Mesh (g : ℝ) (k : ℤ) (U : Families α R L d) (h : ℝ)
    (σ : ℕ → ℕ → ℕ) (Z : ℕ → ℝ → Mixed.Table) :=
  ∀ (i : ℕ) (b : ℝ), 0 < b → b < L i-2*h → ∀ j l,
    Tendsto (fun n => sampled g k U h i b (σ i n) j l) atTop (𝓝 (Z i b j l))

structure WordSeries (S : Spectrum F) (L : ℕ → ℝ) (k : ℤ) (μ h : ℝ)
    (P : ℕ → ℕ → MatrixEntries) (Z : ℕ → ℝ → Mixed.Table) : Prop where
  bound : AllLive S L P
  gram : ∀ (i : ℕ) (b : ℝ), 0 < b → b < L i-2*h → positive (Z i b)
  formula : ∀ (i : ℕ) (b : ℝ), 0 < b → b < L i-2*h → ∀ D z,
    form D z (Z i b) = (corr S L (direction k P D z) μ h i b : ℂ)

theorem FixedWords.list {S : Spectrum (box G R)} (v : FixedWords g k G R S)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R)
    (a : ∀ i, 0 < L i) (w : Width α R d h) (U : Families α R L d) (μ : ℝ) :
    ∃ σ Z P, (∀ i, StrictMono (σ i)) ∧ Mesh g k U h σ Z ∧ WordSeries S L k μ h P Z := by
  choose σ Q s m t using fun i => v α p e (L i) (L i) (a i) (a i) d h w (fun j => U j i)
  have z := fun i b (v : 0 < b) (j : b < L i-2*h) =>
    t i (L i) b μ (a i) v j _ _ (arc p e r (s i) (sub_pos.mpr j)) (arc p e r (s i) v)
  exact ⟨σ,fun i b => recover (pairValue (S.L (L i) (L i)) (Q i) k μ h (L i) b),Q,s,
    fun i b v j => (z i b v j).1,m,fun i b v j => (z i b v j).2.1,
    fun i b v j => (z i b v j).2.2⟩

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
