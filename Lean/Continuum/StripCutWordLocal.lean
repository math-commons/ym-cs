import StripCutWordSample
/-! Keep convergence for all mesh-dependent choices of free arcs. This includes alternative roundings and later diagonal extractions. -/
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

structure Local (g : ℝ) (k : ℤ) (U : Families α R L d) (h : ℝ) (i : ℕ)
    (φ : ℕ → ℕ) (V : ℝ → Mixed.Table) : Prop where
  read : ∀ b : ℝ, 0 < b → b < L i-2*h → ∀ m n : ℕ → ℕ,
    Tendsto (fun r => duration α R r (m r)) atTop (𝓝 (L i-2*h-b)) →
    Tendsto (fun r => duration α R r (n r)) atTop (𝓝 b) →
    ∀ j l, Tendsto (fun r => measurements g k (fun a => U a i)
      (φ r) (m (φ r)) (n (φ r)) j l) atTop (𝓝 (V b j l))

def BoxData (S : Spectrum F) (g : ℝ) (k : ℤ) (U : Families α R L d)
    (μ h : ℝ) (i : ℕ) (φ : ℕ → ℕ) :=
  ∃ (V : ℝ → Mixed.Table) (Q : ℕ → MatrixEntries),
    Local g k U h i φ V ∧ (∀ j, Live (states S L i) (Q j) 1) ∧
    ∀ b : ℝ, 0 < b → b < L i-2*h → positive (V b) ∧
      ∀ D z, form D z (V b) = (pairValue (states S L i) Q k μ h (L i) b D z : ℂ)

lemma BoxData.later {i : ℕ} (u : BoxData S g k U μ h i ψ) (e : Later φ ψ) :
    BoxData S g k U μ h i φ := by
  obtain ⟨V,Q,t,w⟩ := u
  refine ⟨V,Q,⟨?_⟩,w⟩
  intro b p l m n r a j y
  exact later_tendsto e (fun s => measurements g k (fun c => U c i) s (m s) (n s) j y)
    (t.read b p l m n r a j y)

theorem FixedWords.restrict {S : Spectrum (box G R)} (v : FixedWords g k G R S)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R)
    (a : ∀ i, 0 < L i) (w : Width α R d h) (U : Families α R L d)
    (μ : ℝ) (i : ℕ) (t : Pick) :
    ∃ u : Pick, BoxData S g k U μ h i (t.val ∘ u.val) := by
  have j := t.property.tendsto_atTop
  have o : Width (α ∘ t.val) R (d ∘ t.val) h := Tendsto.comp w j
  obtain ⟨u,Q,s,y,z⟩ := v (α ∘ t.val) (fun n => p (t.val n)) (e.comp j) _ _
    (a i) (a i) _ _ o (fun c n => U c i (t.val n))
  refine ⟨⟨u,s⟩,fun b => recover (pairValue (states S L i) Q k μ h (L i) b),Q,⟨?_⟩,y,?_⟩
  · intro b c l m n x f
    have k := j.comp s.tendsto_atTop
    exact (z _ b μ (a i) c l (m ∘ t.val ∘ u) (n ∘ t.val ∘ u) (x.comp k) (f.comp k)).1
  intro b c l
  exact (z _ b μ (a i) c l _ _
    (arc (fun n => p (t.val n)) (e.comp j) r s (sub_pos.mpr l))
    (arc (fun n => p (t.val n)) (e.comp j) r s c)).2

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
