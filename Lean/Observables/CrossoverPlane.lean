import CrossoverLine

/-!
# Transfer any integer dilation between two periods without changing the partition limit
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

theorem Tracks.both (g : Tracks (↑V) G l T X Y A)
    (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits (↑V) L U T) (x : Fits (↑V) L U X) (y : Fits (↑V) L U Y)
    (a : 0 < n) (b : 0 < m) :
    Tendsto (fun i => sheet l (G i) (n*T i) (m*X i) (Y i)) (↑V)
      (𝓝 (heat A (n*m))) := by
  choose P _ s using fun k : ℕ => extract w p t (fun i => k*X i) Y
  choose Q _ u using fun k : ℕ => extract w p x Y (fun i => k*T i)
  have z (k j : ℕ) (r : 0 < k) (q : 0 < j) : heat (P k) j = heat (Q j) k := by
    apply tendsto_nhds_unique ((s k).line w p t (x.scale r) y q)
    exact ((u j).line w p x y (t.scale q) r).congr fun i => (cyclic ..).symm
  have e (j : ℕ) (r : 0 < j) : heat (P 1) j = heat A j := by
    apply tendsto_nhds_unique ((s 1).line w p t (x.scale one_pos) y r)
    exact (g.line w p t x y r).congr fun i => by rw [one_mul]
  have v := (s m).line w p t (x.scale b) y a
  rw [PrimeTrace.product z b n,e _ (Nat.mul_pos b a),Nat.mul_comm m n] at v
  exact v

lemma Tracks.turn (g : Tracks (↑V) G l T X Y A)
    (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits (↑V) L U T) (x : Fits (↑V) L U X) (y : Fits (↑V) L U Y)
    (h : Tracks (↑V) G l X Y T B) :
    ∀ n, 0 < n → heat A n = heat B n := by
  intro n a
  have u := g.both w p t x y one_pos a
  simp only [one_mul] at u
  exact tendsto_nhds_unique u ((h.line w p x y t a).congr fun i => (cyclic ..).symm)

#print axioms Tracks.both
#print axioms Tracks.turn

end YMCS.Five.Exterior.Counts.Crossover
