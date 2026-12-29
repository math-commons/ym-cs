import StripCutMixFreeRows
import StripCutMixActual
/-! Row and column control survive the continuum limit. Also keep the vanishing condition at zero thermal weights. -/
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

def Live (X : ℕ → ℝ) (Q : MatrixEntries) (C : ℝ) :=
  TwoSided Q C ∧ reduce X Q = Q

lemma live_limit {P : ℕ → MatrixEntries} {Q : MatrixEntries} (X : ℕ → ℝ)
    (h : ∀ i, TwoSided (P i) 1) (l : Tendsto P atTop (𝓝 Q)) :
    Live X (reduce X Q) 1 := by
  have s : flipEntry (reduce X Q) = reduce X (flipEntry Q) := by
    funext a
    simp [flipEntry,reduce,and_comm]
  refine ⟨⟨reduced_column (column_limit (.of_forall fun i => (h i).1) l) X,?_⟩,?_⟩
  · rw [s]
    exact reduced_column (column_limit (P := fun i => flipEntry (P i)) (.of_forall fun i =>
      (h i).2) (tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp l i.swap)) X
  funext a
  unfold reduce
  split_ifs <;> rfl

theorem live_common (d : Data f W) (g : HeatList f X) (h : ∀ l i, TwoSided (P l i) 1) :
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
    (∀ l, Live X (Q l) 1) ∧ ∀ D z,
    Matches (W ∘ φ) (fun i => mix D z (fun l => P l (φ i))) X (mix D z Q) := by
  obtain ⟨φ,Q,a,e⟩ := select_entries (A := P) (D := fun _ => 1) (fun j => .of_forall (fun i => (h j i).1))
  refine ⟨φ,fun l => reduce X (Q l),a,fun l => live_limit X (fun i => h l (φ i)) (e l).1,?_⟩
  intro D z
  rw [← reduce_mix]
  exact (d.restrict a.tendsto_atTop).matches g
    (.of_forall fun i => mix_bound D z (fun l => (h l (φ i)).1))
    (mix_limit D z (P := fun l => P l ∘ φ) (fun l => (e l).1))

theorem fixed_live (v : Profile α w g k G) (p : ∀ i, 0 < α i)
    (e : Tendsto α atTop (𝓝[>] 0)) (q : 0 < g) (r : 0 < R) (u : 0 < x) (h : 0 < y)
    (S : Spectrum (box G R)) (U : ℕ → Tests α R x y) :
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
      (∀ j, Live (S.L x y) (Q j) 1) ∧ Limits g k U φ (S.L x y) Q := by
  obtain ⟨T,b⟩ := mixed_exists p q w k R x y
  obtain ⟨P,a,d⟩ := b.two_encode p q r U
  obtain ⟨φ,Q,s,j,l⟩ := live_common (T.data v p e r u h) (S.heat x y u h) a
  exact ⟨φ,Q,s,j,limits s b p e q r d l⟩


end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
