import TorusStressBothDepth
/-! Use a single auxiliary mesh to round every count and compare all six signed masses. -/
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

def jointTest (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ : ℝ) (r : ℕ) (B K : ℝ) (q : Mesh 1) :=
  ∀ x y, threePairs B (K*B) x y →
    comparison k (activeRoute o p o.val θ) r q
      (countAt o θ B q) (countAt o θ x q) (countAt o θ y q)

def sixMasses (k : ℤ) (o : ℕ+) (p : 0 < τ) (θ : ℝ) (r : ℕ) (K : ℝ) :=
  ∃ B : ℝ, 0 < B ∧ ∃ᶠ q in cutFilter 1 1 1, jointTest k o p θ r B K q

lemma six_to_three (f : Replicas.Profile k P) (p : 0 < τ) (u : 1 < o.val)
    (a : 0 < θ) (b : θ < 1) (g : 2 ≤ K) (h : sixMasses k o p θ r K) :
    TripleTime k r K := by
  obtain ⟨B,v,d⟩ := h
  have t : B ≤ K*B := le_mul_of_one_le_left v.le (by linarith)
  refine ⟨B,v,fun x y j => ?_⟩
  obtain ⟨e,l₀⟩ := three_mem t j
  have i := v.trans_le e.1
  have m := v.trans_le l₀.1
  have w := comparison_at k p u a b v i m (cell 1 1 1) r
  have z : effective (slice P x y) B ≤ (r:ℝ)+1/16 :=
    le_of_tendsto_of_frequently (aligned_twin_limit f p u a b v i m (cell 1 1 1))
      ((d.and_eventually w).mono fun _ s => s.2.mp (s.1 x y j))
  letI : (cutFilter x y B).NeBot := thermal_samples one_pos _ (cell_live v i m)
  have s : effective (slice P x y) B < (r:ℝ)+1/8 := by linarith
  exact ((doubled_limit f v i m).eventually (gt_mem_nhds s)).frequently.mono
    (fun _ l => l.le)

end YMCS.Marked.Stress
end
