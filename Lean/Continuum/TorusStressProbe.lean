import TorusStressExpanding
/-! The older two-cube and five-volume hypotheses provide uniform exponential suppression of the finite signed tail at large volume. -/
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
variable {Q : ι → Mesh 1} {N M J K : ι → ℕ}
variable {n m j : ℕ}
open Real Five.Exterior
variable {X : ℕ → ℝ} {A : ι → ℝ} {B : ι → ℕ → ℝ} {Y : ι → ℕ → ℝ}
variable {d : ℕ} {μ C : ℝ} {q : Mesh 1} {V : Region}
open Five.Exterior.LimitRank Shell.LocalPhase
variable {s K B : ℝ} {S : Spectrum (rect P)} {r : ℕ}

variable {o : ℕ+} {θ τ : ℝ}

theorem from_probes (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (e : 0 < r) (g : weakProbe k o p θ r) : LargeVolumes k r := by
  obtain ⟨P,c,_⟩ := Descent.common_profile k (show (0:ℝ)<1 from one_pos)
  exact expanding_of_rank c ((rank_probes p c u a b e).1.mpr g)

theorem from_cube (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (v : 0 < s) (g : ∃ᶠ i in atTop, cubeRatio k o p θ s i ≤ 1+1/1600) :
    LargeVolumes k 1 := by
  obtain ⟨P,c,_⟩ := Descent.common_profile k (show (0:ℝ)<1 from one_pos)
  exact expanding_of_rank c (small_cube p c u a b v g)

theorem from_weak_cube (p : 0 < τ) (u : 1 < o.val) (a : 0 < θ) (b : θ < 1)
    (g : weakCube k o p θ) : LargeVolumes k 1 := by
  obtain ⟨P,c,_⟩ := Descent.common_profile k (show (0:ℝ)<1 from one_pos)
  exact expanding_of_rank c ((one_ratio p c u a b).1.mpr g)

end YMCS.Marked.Stress
end
