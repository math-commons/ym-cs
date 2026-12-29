import StripCutWordLocal
/-! A single mesh subsequence for countably many word widths, all their volumes, tests, and moving free arcs. -/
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

lemma paired (f : ℕ → ℕ → (ℕ → ℕ) → Prop)
    (v : ∀ j i (t : Pick), ∃ u : Pick, f j i (t.val ∘ u.val)) :
    ∃ φ, StrictMono φ ∧ ∀ j i, ∃ ψ, f j i ψ ∧ Later φ ψ := by
  obtain ⟨φ,s,w⟩ := refine_all (fun n => f n.unpair.1 n.unpair.2) fun n => v _ _
  exact ⟨φ,s,fun j i => by simpa only [Nat.unpair_pair] using w (Nat.pair j i)⟩

lemma assemble (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R)
    (q : ∀ i, BoxData S g k U μ h i φ) :
    ∃ Z P, (∀ i, Local g k U h i φ (Z i)) ∧
      Mesh g k U h (fun _ => φ) Z ∧ WordSeries S L k μ h P Z := by
  unfold BoxData at q
  choose Z P l u y using q
  refine ⟨Z,P,l,?_,u,fun i b c g => (y i b c g).1,fun i b c g => (y i b c g).2⟩
  intro i b c g
  exact (l i).read b c g (fun n => ticksAt α R (L i-2*h-b) n - 1)
    (fun n => ticksAt α R b n - 1) (arc p e r strictMono_id (sub_pos.mpr g))
    (arc p e r strictMono_id c)

theorem FixedWords.shared {S : Spectrum (box G R)} (v : FixedWords g k G R S)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) (r : 0 < R)
    (a : ∀ i, 0 < L i) (w : ∀ j, Width α R (D j) (H j))
    (U : ∀ j, Families α R L (D j)) (μ : ℝ) :
    ∃ φ, StrictMono φ ∧ ∀ j, ∃ Z P, (∀ i, Local g k (U j) (H j) i φ (Z i)) ∧
      Mesh g k (U j) (H j) (fun _ => φ) Z ∧ WordSeries S L k μ (H j) P Z := by
  obtain ⟨φ,z,x⟩ := paired (fun j i => BoxData S g k (U j) μ (H j) i)
    (fun j i => v.restrict p e r a (w j) (U j) μ i)
  refine ⟨φ,z,fun j => ?_⟩
  have q (i : ℕ) : BoxData S g k (U j) μ (H j) i φ := by
    obtain ⟨ψ,h,b⟩ := x j i
    exact h.later b
  exact assemble p e r q

end Words

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
