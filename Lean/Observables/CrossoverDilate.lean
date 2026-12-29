import CrossoverTransfer

/-!
# Multiply the time length by any positive integer at the same spacing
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

def longer (w : Mesh 1) (a : 0 < n) : Mesh 1 :=
  ⟨w.a,w.pos,fun j => if j = 2 then
    ⟨n * number w 2,Nat.mul_pos a (w.sides 2).pos⟩ else w.sides j,fun j => by
    split
    · exact (w.counts 2).trans (Nat.le_mul_of_pos_left _ a)
    · exact w.counts j,w.ref,w.ref_count,w.nearest⟩

lemma longer_side (w : Mesh 1) (a : 0 < n) (j : Axis) :
    number (longer w a) j = if j = 2 then n * number w 2 else number w j := by
  simp only [longer,number]
  split <;> rfl

lemma longer_volume (w : Mesh 1) (a : 0 < n) :
    volumeAt (longer w a) / volumeAt w = n := by
  have v : volumeAt w ≠ 0 := by
    have t : 0 < number w 2 := (w.sides 2).pos
    have x : 0 < number w 0 := (w.sides 0).pos
    have y : 0 < number w 1 := (w.sides 1).pos
    unfold volumeAt
    positivity
  rw [div_eq_iff v,volumeAt,volumeAt]
  simp only [longer_side,if_true,if_neg (by decide : (0:Axis) ≠ 2),
    if_neg (by decide : (1:Axis) ≠ 2),Nat.cast_mul,mul_assoc]

theorem Scale.longer (b : Scale φ G L) (a : 0 < n) :
    Peer φ G (fun i => longer (G i) a) L n := by
  obtain ⟨K,c⟩ := b.comparable
  refine ⟨⟨b.spacing,b.diverge,n*K,?_⟩,.of_forall fun _ => rfl,
    tendsto_const_nhds.congr fun i => (longer_volume (G i) a).symm⟩
  filter_upwards [c] with i e j
  rw [longer_side,mul_assoc]
  split
  · exact ⟨(e 2).1.trans (Nat.le_mul_of_pos_left _ a),Nat.mul_le_mul_left n (e 2).2⟩
  exact ⟨(e j).1,(e j).2.trans (Nat.le_mul_of_pos_left _ a)⟩

#print axioms longer_side
#print axioms longer_volume
#print axioms Scale.longer

end YMCS.Five.Exterior.Counts.Crossover
