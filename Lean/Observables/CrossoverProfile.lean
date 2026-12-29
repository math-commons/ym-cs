import CrossoverRatios

/-!
# Simultaneous law for boxes of bounded aspect, even when side ratios oscillate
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

def Peer (φ : Filter α) (G H : α → Mesh 1) (L : α → ℕ) (z : ℝ) :=
  Scale φ H L ∧ (∀ᶠ i in φ, (H i).a = (G i).a) ∧
    Tendsto (fun i => volumeAt (H i) / volumeAt (G i)) φ (𝓝 z)

lemma Scale.self (a : Scale φ G L) : Peer φ G G L 1 := by
  refine ⟨a,.of_forall fun _ => rfl,tendsto_const_nhds.congr' ?_⟩
  filter_upwards with i
  have e (d : Axis) : 0 < number (G i) d := (G i).sides d |>.pos
  have t := e 2
  have x := e 0
  have y := e 1
  exact (div_self (by unfold volumeAt; positivity : volumeAt (G i) ≠ 0)).symm

lemma Peer.refine {ψ : Filter α} (a : Peer φ G H L z) (e : ψ ≤ φ) : Peer ψ G H L z :=
  ⟨a.1.refine e,a.2.1.filter_mono e,a.2.2.mono_left e⟩

theorem Scale.profile (a : Scale (↑V) G L) (p : Clover.Domain l d σ) :
    ∃ A : Fin d → ℝ≥0, ListBound A ∧ Tracks (↑V) G l (count G 2) (count G 0) (count G 1) A ∧
      ∀ H z, Peer (↑V) G H L z → 0 < z ∧
        Tendsto (fun i => bulkWeight l (H i)) (↑V) (𝓝 (curve A z)) := by
  obtain ⟨U,w,c⟩ := a.window p
  obtain ⟨A,e,r⟩ := extract w p (a.fits c 2) (count G 0) (count G 1)
  refine ⟨A,e,r,?_⟩
  intro H z j
  obtain ⟨u,t⟩ := a.ratio j.1 2
  obtain ⟨v,x⟩ := a.ratio j.1 0
  obtain ⟨s,y⟩ := a.ratio j.1 1
  have f := tendsto_nhds_unique j.2.2 (ratio_volume t x y)
  rw [f]
  refine ⟨mul_pos (mul_pos t.1 x.1) y.1,?_⟩
  refine (r.law w p (a.fits c 2) (a.fits c 0) (a.fits c 1)
    (j.1.fits c 2) (j.1.fits c 0) (j.1.fits c 1) t x y).congr' ?_
  filter_upwards [j.2.1] with i b
  rw [sheet,bulkWeight,b]
  rfl

#print axioms Scale.self
#print axioms Peer.refine
#print axioms Scale.profile

end YMCS.Five.Exterior.Counts.Crossover
