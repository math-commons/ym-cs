import AmplitudeAdjust

/-!
# Realizing every positive relative volume with integer periods at the same spacing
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

def target (w : Mesh 1) (z : ℝ) : Mesh 1 :=
  ⟨w.a,w.pos,fun j => if j = 2 then
    ⟨dial z (number w 2),by unfold dial;omega⟩ else w.sides j,fun j => by
    split
    · exact Nat.le_add_left 2 _
    · exact w.counts j,w.ref,w.ref_count,w.nearest⟩

lemma target_count (w : Mesh 1) (z : ℝ) (j : Axis) :
    number (target w z) j = if j = 2 then dial z (number w 2) else number w j := by
  simp only [target,number]
  split <;> rfl

lemma Scale.dial (a : Scale φ G L) (p : 0 < z) :
    Scale φ (fun i => Crossover.target (G i) z) (fun i => Crossover.inset z (L i)) := by
  have b := a.inset p
  obtain ⟨K,c⟩ := b.comparable
  obtain ⟨_,u⟩ := a.comparable
  obtain ⟨J,q⟩ := dial_hi p
  refine ⟨b.spacing,b.diverge,(J+1)*K,?_⟩
  filter_upwards [c,u] with i e y j
  rw [target_count,mul_assoc]
  split
  · exact ⟨inset_lo p (y 2).1,(q _ ((G i).sides 2).pos).trans
      (Nat.mul_le_mul (Nat.le_succ J) (e 2).2)⟩
  exact ⟨(e j).1,(e j).2.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos J))⟩

lemma Scale.ticks (a : Scale φ G L) (j : Axis) :
    Tendsto (fun i => (number (G i) j:ℝ)) φ atTop := by
  obtain ⟨_,b⟩ := a.comparable
  refine tendsto_atTop_mono' _ ?_ a.diverge
  filter_upwards [b,a.spacing.eventually (gt_mem_nhds zero_lt_one)] with i v e
  exact (mul_le_of_le_one_left (by positivity : 0 ≤ (L i:ℝ)) e.le).trans
    (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ two_pos).trans (v j).1))

lemma Scale.ratio_dial (a : Scale φ G L) (p : 0 < z) :
    Ratio φ (count G 2) (count (fun i => Crossover.target (G i) z) 2) z := by
  have b := ((a.ticks 2).const_div_atTop 3).const_add z
  rw [add_zero] at b
  refine ⟨p,tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds b ?_ ?_⟩
  · refine .of_forall fun i => ?_
    have u : 0 < (number (G i) 2:ℝ) := Nat.cast_pos.mpr ((G i).sides 2).pos
    rw [count,count,target_count,if_pos rfl,le_div_iff₀ u,Crossover.dial]
    push_cast
    linarith [Nat.le_ceil (z*number (G i) 2)]
  refine .of_forall fun i => ?_
  have u : 0 < (number (G i) 2:ℝ) := Nat.cast_pos.mpr ((G i).sides 2).pos
  rw [count,count,target_count,if_pos rfl,div_le_iff₀ u,add_mul,div_mul_cancel₀ _ u.ne',Crossover.dial]
  push_cast
  linarith [Nat.ceil_lt_add_one (by positivity : 0 ≤ z*number (G i) 2)]

theorem Scale.target (a : Scale φ G L) (p : 0 < z) :
    Peer φ G (fun i => Crossover.target (G i) z) (fun i => Crossover.inset z (L i)) z := by
  refine ⟨a.dial p,.of_forall fun _ => rfl,?_⟩
  have e (j : Axis) (b : j ≠ 2) :
      Ratio φ (count G j) (count (fun i => Crossover.target (G i) z) j) 1 := by
    refine ⟨one_pos,tendsto_const_nhds.congr fun i => ?_⟩
    rw [count,count,target_count,if_neg b, div_self (Nat.cast_ne_zero.mpr ((G i).sides j).pos.ne')]
  simpa only [mul_one] using ratio_volume (a.ratio_dial p) (e 0 (by decide)) (e 1 (by decide))

#print axioms target_count
#print axioms Scale.dial
#print axioms Scale.ticks
#print axioms Scale.ratio_dial
#print axioms Scale.target

end YMCS.Five.Exterior.Counts.Crossover
