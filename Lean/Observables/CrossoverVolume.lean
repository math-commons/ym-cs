import CrossoverPlane

/-!
# Only the product of the three integer scale factors survives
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

theorem Tracks.box (g : Tracks (↑V) G l T X Y A)
    (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits (↑V) L U T) (x : Fits (↑V) L U X) (y : Fits (↑V) L U Y)
    (a : 0 < n) (b : 0 < m) (c : 0 < j) :
    Tendsto (fun i => sheet l (G i) (n*T i) (m*X i) (j*Y i)) (↑V)
      (𝓝 (heat A (n*m*j))) := by
  obtain ⟨B,_,h⟩ := extract w p y T X
  obtain ⟨D,_,r⟩ := extract w p t X (fun i => j*Y i)
  have v := r.both w p t x (y.scale c) a b
  have f : heat D (n*m) = heat B (j*(n*m)) :=
    tendsto_nhds_unique (r.line w p t x (y.scale c) (Nat.mul_pos a b))
      ((h.both w p y t x c (Nat.mul_pos a b)).congr fun i => cyclic ..)
  rwa [f,h.turn w p y t x g _ (Nat.mul_pos c (Nat.mul_pos a b)),Nat.mul_comm j (n*m)] at v

theorem volume (w : Clover.Window (↑V) G L U (stretch d σ)) (p : Clover.Domain l d σ)
    (t : Fits (↑V) L U T) (x : Fits (↑V) L U X) (y : Fits (↑V) L U Y) :
    ∃ A : Fin d → ℝ≥0, ListBound A ∧
      ∀ n m j : ℕ, 0 < n → 0 < m → 0 < j →
        Tendsto (fun i => sheet l (G i) (n*T i) (m*X i) (j*Y i)) (↑V)
          (𝓝 (heat A (n*m*j))) := by
  obtain ⟨A,b,g⟩ := extract w p t X Y
  exact ⟨A,b,fun _ _ _ => g.box w p t x y⟩

#print axioms Tracks.box
#print axioms volume

end YMCS.Five.Exterior.Counts.Crossover
