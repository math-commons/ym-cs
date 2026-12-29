import SpanArc
/-!
# Rounding on both full edge intervals of one actual Wilson mesh
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.WindowTest
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox
open Torus.ShortTrace (Padded)
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

open FiveBox.ConvexMesh
variable {f : ℕ → ℝ} {N H : ℕ}
open Corner (Edge Within)

def steps (B : Schedule) (j L : ℕ) := (L-1)*B.count j

lemma match_path (B : Schedule) (l j x : ℕ) (y₀ : 0 < y) (t₀ : 0 < t) :
    B.pathLog l j x (steps B j y) t = B.logs l j (t,x,y) := by
  apply B.path_match l j x t₀ y₀
  unfold steps
  rw [Nat.sub_mul,one_mul,Nat.add_sub_of_le (Nat.le_mul_of_pos_left _ y₀)]

lemma span_nonneg (B : Schedule) (l j : ℕ) (z : 3 ≤ L) (g : c+c = L+1) :
    0 ≤ delta (B.logs l j) L c :=
  (nonnegative B l j one_pos one_pos z g).trans (controlled B l j z g
    (.inl rfl) (.inl (.inl rfl)))

lemma arc (B : Schedule) (l j : ℕ) (z : 3 ≤ L) (g : c+c = L+1) (u : Edge L x) :
    Arc (B.pathLog l j x) (steps B j L) (3*delta (B.logs l j) L c) := by
  have pos := B.count_pos j
  have p : 0 < L := by omega
  have q : 0 < c := by omega
  have e : steps B j L = steps B j c + steps B j c := by
    unfold steps
    rw [← add_mul,show c-1+(c-1)=L-1 by omega]
  have s := span_nonneg B l j z g
  have d : 0 < steps B j L := Nat.mul_pos (by omega) pos
  refine ⟨d,by omega,B.path_samples l j x,fun t _ _ => B.path_mid l j x t,?_,?_,?_⟩
  · intro t h k
    rw [show steps B j L / 2 = steps B j c by omega,B.path_left l j x h,
      match_path B l j x p h,match_path B l j x q h]
    exact across B l j z g u h k
  · rw [(B.path_first l j x).1]
    exact (estimates B l j z g u (.inl (.inl rfl))).bend.trans (by linarith only [s])
  · unfold ConvexMesh.bend
    rw [match_path B l j x p one_pos,match_path B l j x p (by decide : 0 < 3),
      match_path B l j x p two_pos]
    exact (estimates B l j z g u (.inl (.inr rfl))).bend.trans (by linarith only [s])

theorem round_edge (B : Schedule) (l j : ℕ) (z : 3 ≤ L) (g : c+c = L+1) (u : Edge L x)
    (w : 3*delta (B.logs l j) L c ≤ 1/128) :
    Rounds (logCount (B.logs l j) x 1) (logCount (B.logs l j) x L)
      (steps B j L) (3*delta (B.logs l j) L c) := by
  have h := (arc B l j z g u).rounds w
  rw [(B.path_first l j x).2] at h
  have p : 0 < L := by omega
  rw [show headLog (B.pathLog l j x (steps B j L)) = logCount (B.logs l j) x L by
    rw [headLog,logCount,match_path B l j x p one_pos,match_path B l j x p two_pos]] at h
  exact h

#print axioms arc
#print axioms round_edge

end YMCS.Marked.FiniteLevel.WindowTest
