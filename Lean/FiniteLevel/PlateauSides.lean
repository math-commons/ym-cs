import PlateauCross
/-!
# Two spatial axis changes for the full spectral tail
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Plateau
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {r n m k K i j : ℕ} {x y t s h d D B R C b ε δ z u v : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X : ℕ → ℝ}
def Patch (F : Box) (d B δ : ℝ) (K : ℕ) :=
  ∀ x ∈ Set.Icc (1:ℝ) B, ∀ y ∈ Set.Icc (1:ℝ) B, Band (fun t => F t x y) d B δ K

lemma heat_change (w : HeatList f X) (a : ∀ t, 0 < t → f t = g t) : HeatList g X := by
  refine ⟨w.1,w.2.1,fun s p => ?_⟩
  rw [← a s p]
  exact w.2.2 s p

lemma Band.change (w : Band f d B δ K) (a : ∀ t, 0 < t → f t = g t) :
    Band g d B δ K := by
  obtain ⟨X,v,b⟩ := w.heat
  refine ⟨fun s p => ?_,X,heat_change v a,b⟩
  rw [← a s (one_pos.trans_le p.1)]
  exact w.flat _ p

lemma Patch.first (a : Patch F d B δ K) (w : Trace F) (l : 3 ≤ B)
    (e : 0 ≤ δ) (c : sideCost*δ ≤ 1/128) (j : 0 < K)
    (u : x ∈ Set.Icc (1:ℝ) (2*B)) (v : y ∈ Set.Icc (1:ℝ) B) :
    Band (fun t => F t x y) d B (sideCost*δ) K := by
  have p := one_pos.trans_le u.1
  have q := one_pos.trans_le v.1
  refine widen (G:=fun x t => F t x y) (fun z hz => a _ hz _ v) ?_ (w.lists p q) l e c j u
  intro t ht
  have r := one_pos.trans_le ht.1
  apply (a _ v _ ht).change
  intro z hz
  exact (w.turn r hz q).trans (w.turn q r hz) |>.symm

lemma Patch.other (a : Patch F d B δ K) (w : Trace F) (l : 3 ≤ B)
    (e : 0 ≤ δ) (c : sideCost*δ ≤ 1/128) (j : 0 < K)
    (u : x ∈ Set.Icc (1:ℝ) B) (v : y ∈ Set.Icc (1:ℝ) (2*B)) :
    Band (fun t => F t x y) d B (sideCost*δ) K := by
  have p := one_pos.trans_le u.1
  have q := one_pos.trans_le v.1
  refine widen (G:=fun y t => F t x y) (fun z hz => a _ u _ hz) ?_ (w.lists p q) l e c j v
  intro t ht
  apply (a _ ht _ u).change
  intro z hz
  exact (w.turn (one_pos.trans_le ht.1) p hz).symm

def cost : ℝ := sideCost * sideCost

lemma cost_large : 128 ≤ sideCost ∧ 128 ≤ cost := by norm_num [cost,sideCost]

theorem Patch.both (a : Patch F d B δ K) (w : Trace F) (l : 3 ≤ B)
    (e : 0 ≤ δ) (c : cost*δ ≤ 1/128) (j : 0 < K)
    (u : x ∈ Set.Icc (1:ℝ) (2*B)) (v : y ∈ Set.Icc (1:ℝ) (2*B)) :
    Band (fun t => F t x y) d B (cost*δ) K := by
  have p := one_pos.trans_le u.1
  have q := one_pos.trans_le v.1
  have b : sideCost*δ ≤ 1/128 := by unfold cost sideCost at c;unfold sideCost;linarith
  rw [cost,mul_assoc] at c ⊢
  refine widen (G:=fun y t => F t x y) (fun z hz => a.first w l e b j u hz)
    ?_ (w.lists p q) l (by unfold sideCost; positivity) c j v
  intro t ht
  have r := one_pos.trans_le ht.1
  have left := a.other w l e b j ht u
  apply left.change
  intro z hz
  exact (w.turn r p hz).symm

#print axioms heat_change
#print axioms Band.change
#print axioms Patch.first
#print axioms Patch.other
#print axioms Patch.both
end YMCS.Marked.FiniteLevel.Plateau
