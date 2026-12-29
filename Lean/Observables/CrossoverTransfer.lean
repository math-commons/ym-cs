import CrossoverFlat

/-!
# Volume matching and propagation of a measured plateau along the original family
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical NNReal
namespace YMCS.Five.Exterior.Counts.Crossover
open Torus Torus.ShortTrace LimitRank Torus.ObservationGrid
open YMCS.Marked
open Slab.AlongTime
open Stress (bareList bare_valid)
open Corner.Clover (Window Domain aspect bulkWeight)
open Corner.Dominance (Frame)
open PrimeTrace (heat)
variable {β M σ : ℝ} {k : ℤ} {l d : ℕ}
variable {n m j i a b c s t x y u v J K : ℕ}
variable {α : Type} {φ : Filter α} {V : Ultrafilter α} {G : α → Mesh 1}
variable {L U T X Y : α → ℕ} {A B : Fin d → ℝ≥0}

open InfiniteBox.Discrete (number)
open Corner.Dominance (stretch_eq)

open Corner

variable {ρ : ℝ}

variable {T' X' Y' : α → ℕ} {f g h z : ℝ}
open PrimeTrace (elements detect read_elements heat_zero)

variable {H : α → Mesh 1} {j₀ : Axis}

variable {D : α → Mesh 1}

theorem Scale.matching (a : Scale φ G L) (p : Clover.Domain l d σ) (b : Peer φ G H L 1) :
    Tendsto (fun i => bulkWeight l (H i) - bulkWeight l (G i)) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V e
  obtain ⟨_,_,_,u⟩ := (a.refine e).profile p
  simpa only [sub_self] using
    (u _ _ (b.refine e)).2.sub (u _ _ (a.self.refine e)).2

theorem Scale.plateau (a : Scale φ G L) (p : Clover.Domain l d σ)
    (b : Peer φ G H L f) (s : 1 < f)
    (u : Tendsto (fun i => bulkWeight l (H i) - bulkWeight l (G i)) φ (𝓝 0))
    (v : Peer φ G D L z) :
    Tendsto (fun i => bulkWeight l (D i) - bulkWeight l (G i)) φ (𝓝 0) := by
  rw [tendsto_iff_ultrafilter]
  intro V e
  obtain ⟨A,r,_,g⟩ := (a.refine e).profile p
  have x := (g _ _ (a.self.refine e)).2
  have y := (g _ _ (b.refine e)).2
  obtain ⟨q,j⟩ := g _ _ (v.refine e)
  have w := r.flat one_pos s (sub_eq_zero.mp (tendsto_nhds_unique
    (y.sub x) (u.mono_left e))).symm
  have t := j.sub x
  rwa [flat_value w q,flat_value w one_pos,sub_self] at t

theorem Scale.saturation (a : Scale φ G L) (p : Clover.Domain l d σ)
    (c : Tendsto (fun i => bulkWeight l (G i)) φ (𝓝 (d:ℝ))) (v : Peer φ G H L z) :
    Tendsto (fun i => bulkWeight l (H i)) φ (𝓝 (d:ℝ)) := by
  rw [tendsto_iff_ultrafilter]
  intro V e
  obtain ⟨A,r,_,g⟩ := (a.refine e).profile p
  have y := r.saturated (tendsto_nhds_unique (g _ _ (a.self.refine e)).2 (c.mono_left e))
  have u := (g _ _ (v.refine e)).2
  rwa [saturated_value y] at u

#print axioms Scale.matching
#print axioms Scale.plateau
#print axioms Scale.saturation

end YMCS.Five.Exterior.Counts.Crossover
