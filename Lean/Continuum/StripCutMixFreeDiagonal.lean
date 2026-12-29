import StripCutMixFreeSelect
/-! Simultaneous positive-time laws on one volume subsequence, without any spectral estimate. -/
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

theorem select_controlled {μ : ℝ} {L : ℕ → ℝ} {S : Spectrum F}
    (m : 0 < μ) (l : Tendsto L atTop atTop)
    (P : ℕ → ℕ → MatrixEntries)
    (c : ∀ i, Controlled S L (P i)) :
    ∃ (φ : ℕ → ℕ) (ν : ℕ → FiniteMeasure Heat), StrictMono φ ∧
      ∀ i, Plane S (L ∘ φ) (P i ∘ φ) μ 0 (heatMoment (ν i)) := by
  let q := fun i (φ : ℕ → ℕ) =>
    ∃ ν : FiniteMeasure Heat, Plane S (L ∘ φ) (P i ∘ φ) μ 0 (heatMoment ν)
  have b (i : ℕ) (φ : Pick) : ∃ ψ : Pick, q i (φ.val ∘ ψ.val) := by
    obtain ⟨ν,ψ,k,a⟩ := ((c i).sub φ.val).select (l.comp φ.property.tendsto_atTop) m
    exact ⟨⟨ψ,k⟩,ν,a⟩
  obtain ⟨φ,k,v⟩ := refine_all q b
  have w (i : ℕ) : ∃ ν : FiniteMeasure Heat,
      Plane S (L ∘ φ) (P i ∘ φ) μ 0 (heatMoment ν) := by
    obtain ⟨ψ,⟨ν,a⟩,e⟩ := v i
    exact ⟨ν,fun s p => e.keep (fun n => corr S L (P i) μ 0 n s) (a s p)⟩
  choose ν y using w
  exact ⟨φ,ν,k,y⟩


end Mixed

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
