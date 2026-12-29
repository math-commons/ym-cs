import CrossoverInside

/-!
# Every peer fits the same family of marked transfer cuts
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


open Dominance (Approximates reads paid sampleSum Squared)
open Torus.Bridge Torus.Rigid
open Stress (unitWeight)
variable {r : α → ℕ} {W : α → Torus.Bridge.Chart.Input → ℂ} {C : ℝ}
variable {b₀ : Fin d → ℝ} {c₀ : α → Fin d → ℝ}

variable {S : Finset ℝ} {c b : ℝ → ℝ}

variable {I J : Type} {P : ℕ → ℝ} {D₀ : ℕ → ℝ → ℝ}
variable {κ : I → ℝ} {τ : J → ℝ} {Λ : I → ℝ → ℝ} {Γ : J → ℝ → ℝ}

variable {K₁ : Type} {υ : K₁ → ℝ}
variable {P₁ : J → K₁ → ℝ → ℝ} {P₂ : K₁ → I → ℝ → ℝ} {P₃ : I → J → ℝ → ℝ}
variable {R : I → J → K₁ → α → ℝ}

lemma Scale.room (a : Scale φ G T) (b : Scale φ H T) (u : ∀ᶠ i in φ, T i ≤ U i) (j : Axis) :
    Space φ (innerLength G T) U (count H j) := by
  obtain ⟨k,t⟩ := b.fits u j
  constructor
  · refine ⟨k,?_⟩
    filter_upwards [a.short_below,t] with i z r
    exact ⟨(Nat.mul_le_mul_left 2 z).trans r.1,r.2⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds a.short_zero
    (.of_forall fun i => by positivity) ?_
  filter_upwards [a.live,t] with i p r
  have v : 0 < count H j i := lt_of_lt_of_le (Nat.mul_pos (by decide) p) r.1
  rw [div_le_div_iff₀ (Nat.cast_pos.mpr v) (Nat.cast_pos.mpr p),Nat.cast_mul]
  have q := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr r.1)
    (show 0 ≤ (innerLength G T i:ℝ) from by positivity)
  rw [Nat.cast_mul] at q
  linarith only [q]

lemma Peer.sides (a : Scale (↑V) G T) (b : Peer (↑V) G H T z)
    (u : ∀ᶠ i in (V:Filter α), T i ≤ U i) :
    ∃ F : ∀ j, Side (↑V) (innerLength G T) U (count G j),
      (∀ j, (F j).len = count H j) ∧ (F 2).rate * (F 0).rate * (F 1).rate = z := by
  choose y e using a.ratio b.1
  refine ⟨fun j => ⟨_,_,a.room b.1 u j,e j⟩,fun _ => rfl,?_⟩
  exact tendsto_nhds_unique (ratio_volume (e 2) (e 0) (e 1)) b.2.2

lemma Grid.peers (a : Scale (↑V) G T) (u : ∀ᶠ i in (V:Filter α), T i ≤ U i)
    (b : Grid (↑V) G l (innerLength G T) U (count G 2) (count G 0) (count G 1) A)
    (w : Clover.Window (↑V) G (innerLength G T) U (stretch d σ)) (p : Clover.Domain l d σ)
    (g : Probe (↑V) G l (innerLength G T) U W C) :
    ∃ c, BoundedOn (bases A) (d*(2*C)) c ∧ ∀ H z, Peer (↑V) G H T z →
      Tendsto (markAt l G W (count H 2) (count H 0) (count H 1)) (↑V)
        (𝓝 (series (bases A) c z)) := by
  obtain ⟨c,t,y⟩ := b.marked w p (a.room a u 2) (a.room a u 0) (a.room a u 1) g
  refine ⟨c,t,?_⟩
  intro H z f
  obtain ⟨F,e,r⟩ := f.sides a u
  have s := y (F 2) (F 0) (F 1)
  rwa [e,e,e,r] at s

#print axioms Scale.room
#print axioms Peer.sides
#print axioms Grid.peers

end YMCS.Five.Exterior.Counts.Crossover
