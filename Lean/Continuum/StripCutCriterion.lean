import StripCutSignal
/-! The same raw five shapes as the scalar theorem imply spectral exclusion for true signed slice autocorrelations, after taking the stated subsequences. -/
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
open MeasureTheory
open ObservationGrid (Candidate TrueLimit)
variable {g : ℝ} {k : ℤ} {G : Period → ℝ} {α L : ℕ → ℝ} {S : Spectrum (box G R)}
    {U : FamilyTests α R L} {σ : ℕ → ℕ → ℕ} {Z : ℕ → ℕ → ℝ → ℝ}
    {ρ : ℕ → FiniteMeasure ℝ}

open ObservationGrid (slide)
variable {H : ℝ}

theorem raw_pairs (q : 0 < g) (a : 0 < H) (e : 0 < R) (w : Witness g k H R ε r)
    (p : 0 < r) (m : 0 < M) (j : 256*ε*((r:ℝ)+1) ≤ 1) (z : ready r M (6880*ε)) :
    ∃ μ : ℝ, 0 < μ ∧ PhysicalPairs g k R μ := by
  obtain ⟨G,v,d,_,_,b⟩ := raw_result k q e a
  have u := b r p M m ε j z w 0
  rw [show slide G 0 = G by funext L; simp [slide]] at u
  exact physical_pairs q e v d u

theorem sharp_pairs (q : 0 < g) (a : 0 < H) (e : 0 < R)
    (w : Witness g k H R ε 1) (j : ε ≤ 1/102400) :
    ∃ μ : ℝ, 0 < μ ∧ PhysicalPairs g k R μ := by
  obtain ⟨G,v,d,_,b,_⟩ := raw_result k q e a
  have u := b ε j w 0
  rw [show slide G 0 = G by funext L; simp [slide]] at u
  exact physical_pairs q e v d u

theorem along_pairs (q : 0 < g) (v : Candidate g k G) (d : TrueLimit g k G) (l : Along G) :
    ∃ R μ : ℝ, 0 < R ∧ 0 < μ ∧ PhysicalPairs g k R μ := by
  obtain ⟨R,_,h,u⟩ := (criterion_iff q v 0).mp l
  rw [show slide G 0 = G by funext L; simp [slide]] at u
  obtain ⟨μ,b,t⟩ := physical_pairs q h v d u
  exact ⟨R,μ,h,b,t⟩

theorem Iterated.lower (d : Iterated g k U μ σ φ Z ρ) (l : Tendsto L atTop atTop)
    (p : 0 < b) (h : ∀ᶠ i in atTop, ∀ᶠ n in atTop, δ ≤ differenceAt g k U j b i n) :
    4*δ ≤ (ρ j : Measure ℝ).real (Set.Ioi 0) := by
  apply d.signal l p
  filter_upwards [d.volume.tendsto_atTop.eventually h] with i a
  exact (d.mesh (φ i)).tendsto_atTop.eventually a

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
