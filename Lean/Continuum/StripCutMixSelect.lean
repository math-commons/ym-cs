import StripCutMixGram
import StripCutMixBound
import StripCutSequences
/-! Pointwise compactness of the basis insertions suffices for every complex coefficient vector. -/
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
open YMCS.StripPrice.Cut (Mat)
open Bridge.Chart
open ObservationGrid (cell roundSize raster round_side Candidate Profile)
open Vacuum.Forest (count)
open scoped Classical
variable {H : Panel} {c δ : ℝ} {m : ℕ}

variable {g β : ℝ} {k : ℤ} {A B : ℕ} {α w : ℕ → ℝ} {G : Period → ℝ}

open Matrix MeasureTheory
open scoped ComplexOrder ComplexConjugate MatrixOrder
open Bridge WilsonSlice Bridge.Plane YMCS.Torus.Bridge.Strip
open Vacuum.Forest.Coupling Vacuum.Comparison
variable {N : Shape} {I J : Type} [Fintype I] [Fintype J]

variable {T : Tower α w g k R x y} {U : ℕ → Tests α R x y}
    {P : ℕ → ℕ → MatrixEntries} {Q : ℕ → MatrixEntries} {M₁ M₂ : ℕ → ℕ}

lemma reduce_mix (X : ℕ → ℝ) (Q : ℕ → MatrixEntries) (D : Finset ℕ) (z : ℕ → ℂ) :
    reduce X (mix D z Q) = mix D z (fun i => reduce X (Q i)) := by
  funext ij
  by_cases a : 0 < X ij.1 ∧ 0 < X ij.2 <;> simp [mix,reduce,Finset.sum_apply,a]

theorem common (d : Data f W) (g : HeatList f X) (h : ∀ l i, Bounded (P l i) 1) :
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
    (∀ l, Bounded (Q l) 1) ∧ ∀ D z,
    Matches (W ∘ φ) (fun i => mix D z (fun l => P l (φ i))) X (mix D z Q) := by
  obtain ⟨φ,Q,a,e⟩ := select_entries (A := P) (D := fun _ => 1) (fun j => .of_forall (h j))
  refine ⟨φ,fun l => reduce X (Q l),a,fun l => reduced_column (e l).2 X,?_⟩
  intro D z
  rw [← reduce_mix]
  exact (d.restrict a.tendsto_atTop).matches g
    (.of_forall fun i => mix_bound D z (fun l => h l (φ i)))
    (mix_limit D z (P := fun l => P l ∘ φ) (fun l => (e l).1))

def value (X : ℕ → ℝ) (Q : ℕ → MatrixEntries) (k : ℤ) (μ t b : ℝ)
    (D : Finset ℕ) (z : ℕ → ℂ) :=
  ∑' j, pairTerms (mix D (orient k ∘ z) Q) X μ 0 t b j

lemma recover_forms {A : ℕ → Table} {f : Finset ℕ → (ℕ → ℂ) → ℝ}
    (h : ∀ D z, Tendsto (fun n => form D z (A n)) atTop (𝓝 (f D z : ℂ))) :
    (∀ i j, Tendsto (fun n => A n i j) atTop (𝓝 (recover f i j))) ∧
    ∀ D z, form D z (recover f) = (f D z : ℂ) := by
  have u := recover_limit (A := A) (f := f) (fun i j a => h _ _)
  exact ⟨u,fun D z => tendsto_nhds_unique (form_limit D z u) (h D z)⟩

end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
