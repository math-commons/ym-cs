import StripCutFixed
/-! Use the previously verified all-mesh scalar limit. The input sequence of positive spacings is arbitrary and need not be monotone. -/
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

variable {T : Tower α w g k R x y} {U : Tests α R x y} {P : ℕ → MatrixEntries}
    {Q : MatrixEntries} {M₁ M₂ : ℕ → ℕ}

open ObservationGrid

open Refinements
set_option maxHeartbeats 750000 in
lemma any_profile (v : Candidate g k G) (d : TrueLimit g k G)
    (p : ∀ i, 0 < α i) (e : Tendsto α atTop (𝓝[>] 0)) :
    Profile α (truePrice α g k) g k G := by
  obtain ⟨_,_,_,_,h⟩ := v
  refine ⟨h.1,?_⟩
  intro L q
  let w : ℕ × Shape → ObservationGrid.Input := fun i => (⟨α i.1,p i.1⟩,i.2)
  have a : Tendsto w (boxes α L) (approach barePeriods L) :=
    tendsto_comap_iff.mpr (global_size α L)
  refine ⟨boxes_hit e q,?_⟩
  change Tendsto (fun i => delivered α (truePrice α g k) g k i) (boxes α L) (𝓝 (G L))
  simpa only [Function.comp_def,delivered,ShortTrace.normalized,truePrice,
      ObservationGrid.excess,extra,ObservationGrid.bare,w]
    using (d L q).comp a

def FixedPairs (g : ℝ) (k : ℤ) (G : Period → ℝ) (R : ℝ) (S : Exterior.Spectrum (box G R)) :=
  ∀ (α : ℕ → ℝ), (∀ i, 0 < α i) → Tendsto α atTop (𝓝[>] 0) →
    ∀ x y : ℝ, 0 < x → 0 < y → ∀ U : ℕ → Tests α R x y,
    ∃ (φ : ℕ → ℕ) (Q : ℕ → MatrixEntries), StrictMono φ ∧
      ∀ j, Bounded (Q j) 1 ∧ PairLimits g k (U j) φ (S.L x y) (Q j)

theorem actual_pairs (k : ℤ) (q : 0 < g) (r : 0 < R) :
    ∃ (G : Period → ℝ) (S : Exterior.Spectrum (box G R)),
      Candidate g k G ∧ TrueLimit g k G ∧ FixedPairs g k G R S := by
  obtain ⟨G,v,d,_⟩ := Descent.common_profile k q
  obtain ⟨S⟩ := candidate_spectrum v q r
  exact ⟨G,S,v,d,fun _ a e _ _ h l => fixed (any_profile v d a e) a e q r h l S⟩

end Cutoff

end Strip

end Exterior
end YMCS.Five
end
