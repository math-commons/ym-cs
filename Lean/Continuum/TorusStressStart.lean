import TorusStressTempTail
import TorusStressMarch
/-! Read the cutoff tail at a prescribed physical time on the same spatial rectangle. -/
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

def startCount (B : ℝ) (q : Mesh 1) := max 2 (ticks (fun q : Mesh 1 => q.a) B q)

def startGrid (B : ℝ) (q : Mesh 1) : Mesh 1 :=
  let n : ℕ+ := ⟨startCount B q,by unfold startCount; omega⟩
  ⟨q.a,q.pos,fun i => if i = 2 then n else q.sides i,
    fun i => by split; exact le_max_left _ _; exact q.counts i,q.ref,q.ref_count,q.nearest⟩

lemma start_count (p : 0 < B) (x y : ℝ) :
    Tendsto (fun q : Mesh 1 => q.a*startCount B q) (cutFilter x y 1) (𝓝 B) := by
  have d := (mesh_axes (cell 1 x y)).1
  have r := ticks_limit (fun q => q.pos) d p
  refine Tendsto.congr' ?_ r
  filter_upwards [many d r p 2] with q h
  rw [startCount,max_eq_right h]

lemma start_grid (p : 0 < B) (x y : ℝ) :
    Tendsto (startGrid B) (cutFilter x y 1) (cutFilter x y B) := by
  obtain ⟨d,g⟩ := mesh_axes (cell 1 x y)
  have h := tendsto_pi_nhds.mp g
  refine tendsto_comap_iff.mpr (Tendsto.prodMk_nhds d (tendsto_pi_nhds.mpr fun i => ?_))
  fin_cases i
  · exact h 0
  · exact h 1
  exact start_count p x y

lemma start_tail (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (p : 0 < B) (a : 0 < x) (b : 0 < y) (d : ℕ) :
    Tendsto (fun q => rawTail k q d (startCount B q)) (cutFilter x y 1)
      (𝓝 (rest (unitWeight (S.L x y)) d B)) :=
  (tail_limit f S p a b d).comp (start_grid p x y)

end YMCS.Marked.Stress
end
