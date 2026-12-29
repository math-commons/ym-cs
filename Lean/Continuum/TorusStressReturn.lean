import TorusStressProbe
/-! A uniform tail survives removal of the regulator at fixed physical lengths. The order of the two limits is explicit. -/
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

lemma Near.along {G : Mesh 1 → Prop} (v : Near V G) (w : (x,y) ∈ V) (t : ℝ) :
    ∀ᶠ q in cutFilter x y t, G q := by
  obtain ⟨ε,p,g⟩ := v
  obtain ⟨a,c⟩ := mesh_axes (cell t x y)
  have d : Tendsto footprint (cutFilter x y t) (𝓝 (x,y)) :=
    (tendsto_pi_nhds.mp c 0).prodMk_nhds (tendsto_pi_nhds.mp c 1)
  filter_upwards [a.eventually (gt_mem_nhds p),Metric.tendsto_nhds.mp d ε p] with q u r
  exact g (x,y) w q u r

theorem tail_return (f : Replicas.Profile k P) (S : Spectrum (rect P))
    (v : Near V (LongTail k d B μ C)) (w : (x,y) ∈ V)
    (p : 0 < t) (a : 0 < x) (b : 0 < y) (u : 2*B < t) :
    rest (unitWeight (S.L x y)) d t ≤ C * exp (-μ*t) := by
  letI := (cut_reads f a b).live t p
  have m : Tendsto (fun q : Mesh 1 => q.a*(q.sides 2).val)
      (cutFilter x y t) (𝓝 t) := tendsto_pi_nhds.mp (mesh_axes (cell t x y)).2 2
  refine le_of_tendsto_of_tendsto (tail_limit f S p a b d)
    ((m.const_mul (-μ)).rexp.const_mul C) ?_
  filter_upwards [v.along w t,m.eventually (lt_mem_nhds u)] with q h e
  exact h (q.sides 2).val e.le

end YMCS.Marked.Stress
end
