import TorusStressClosingGaps
/-! Joint criteria for the original fixed torus, scalar excitation and growing-volume decay. No estimate on an interacting level is assumed in obtaining these equivalences. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Stress
open Torus Torus.Rigid Torus.ObservationGrid Torus.ShortTrace
open Stencil Replicas
variable {L : Period} {P : Period → ℝ} {k : ℤ}
variable {D : Five.Box} {t x y z u v a b : ℝ}
variable {ι : Type*} {l : Filter ι} {f g : ℝ → ℝ}

open Torus.Bridge.Chart
variable {Q : ι → Mesh 1} {N M J : ι → ℕ}
variable {n m j : ℕ}
open Shell Shell.LocalPhase
variable {R : Selection} {o : ℕ+} {θ τ : ℝ}
open Shell.Unpaired Shell.MarkFlow
open Real

open Five.Exterior Five.Exterior.LimitRank
variable {B H K T : ℝ} {r : ℕ}

theorem thermal_criteria (v : 0 < r) :
    ∃ K : ℝ, 2 ≤ K ∧ ∀ (k : ℤ) (o : ℕ+) (τ θ : ℝ) (p : 0 < τ), 1 < o.val →
    0 < θ → θ < 1 → ∃ P, Candidate 1 k P ∧ TrueLimit 1 k P ∧
      (∀ g H : ℝ, 0 < g → 0 < H → (FixedTorusLimit g k H ↔
        (∀ L ∈ sizes, WindowTest k L (endpoint k)) ∧ SeparatedProducts k)) ∧
      (∀ V : Region, IsCompact V → V ⊆ spatial →
        ∃ (d : ℕ) (μ C : ℝ), 0 < μ ∧ 0 < C ∧ Near V (LateBound k d μ C)) ∧
      (finiteRank P r ↔ weakProbe k o p θ r) ∧
      (finiteRank P r ↔ sixMasses k o p θ r K) ∧
      (finiteRank P r ↔ LargeVolumes k r) ∧
      (finiteRank P r → (sheetWitness k ↔ anySignal k) ∧
        (closing k ↔ ¬commonRate k) ∧
        ∃ d : ℕ, 0 < d ∧ d ≤ r ∧ (commonRate k ↔ growing (keptCount k d)) ∧
          ∃ z : ℝ, Uniform (rect (relative P 1)) z (log d)) := by
  obtain ⟨K,g,i⟩ := six_width v
  refine ⟨K,g,fun k o τ θ p u a b => ?_⟩
  obtain ⟨P,c,z,_⟩ := Descent.common_profile k (show (0:ℝ)<1 from one_pos)
  exact ⟨P,c,z,fun _ _ j l => fixed_single k j l,fun _ => compact_late k,
    (rank_probes p c u a b v).1,(i k P c o τ θ p u a b).1.symm,rank_iff_decay c v,
    fun w => ⟨force_iff c w,closing_iff c w,level_criterion c w⟩⟩

theorem cube_rate (k : ℤ) (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (w : weakCube k o p θ) : commonRate k := by
  obtain ⟨P,c,_⟩ := Descent.common_profile k (show (0:ℝ)<1 from one_pos)
  exact single_rate c ((one_ratio p c u a b).1.mpr w)

end YMCS.Marked.Stress
end
