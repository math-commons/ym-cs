import SignedFiveTraceBound
import SignedFiveCoreRatio
import SignedFiveReadInteger
/-! Entry point importing the entire extension. The two goals have distinct analytic tests. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.ObservationGrid
variable {q : Mesh 1} {R : Selection} {o : ℕ+} {θ τ s t x y : ℝ} {P : Period → ℝ}

open Five.Exterior
variable {u v : ℝ}
open Five.Exterior.LimitRank
variable {z A : ℝ}
open MarkFlow

theorem joint_criteria (k : ℤ) {g H δ : ℝ} (hg : 0 < g) (hH : 0 < H) (i : 0 < δ)
    (p : 0 < τ) (w : 1 < o.val) (t₀ : 0 < θ) (b₀ : θ < 1) :
    ∃ P, Candidate 1 k P ∧ TrueLimit 1 k P ∧
      (FixedTorusLimit g k H ↔ DyadicTests (CenteredNet δ) o θ k.natAbs
        (activeRoute o p o.val θ) (activeRoute 1 p o.val θ)) ∧
      (finiteRank P 1 ↔ weakCube k o p θ) ∧
      (∀ r : ℕ, 0 < r → (finiteRank P r ↔ weakProbe k o p θ r)) ∧
      (∀ r : ℕ, 0 < r → weakProbe k o p θ r →
        ∃ d : ℕ, 0 < d ∧ d ≤ r ∧ cubeApproaches k o p θ ((d:ℝ)^7) ∧
          ∀ m : ℕ, finiteRank P m ↔ d ≤ m) := by
  obtain ⟨P,c,z,_⟩ := YMCS.Descent.common_profile k (show (0:ℝ) < 1 from one_pos)
  exact ⟨P,c,z,halving_criterion k i p w t₀ b₀ hg hH,(one_ratio p c w t₀ b₀).1,
    fun _ j => (rank_probes p c w t₀ b₀ j).1,
    fun _ j f => read_minimum p c w t₀ b₀ ((rank_probes p c w t₀ b₀ j).1.mpr f)⟩

end YMCS.Marked.Shell.LocalPhase
end
