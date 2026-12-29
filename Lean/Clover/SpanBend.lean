import SpanChord
/-!
# The sum of line curvatures at an arbitrary odd aspect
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

def curve (F : Logs) (L c x y : ℕ) :=
  F (1,x,y)+F (L,x,y)-2*F (c,x,y)

def delta (F : Logs) (L c : ℕ) :=
  F (1,1,1)+3*F (1,1,L)+3*F (1,L,L)+F (L,L,L)-8*F (c,c,c)

theorem split_delta (u : CyclicLogs F) (p : 0 < L) (q : 0 < c) :
    delta F L c =
      curve F L c 1 1 + curve F L c 1 L + curve F L c L 1 + curve F L c L L +
      2*curve F L c 1 c + 2*curve F L c L c + 4*curve F L c c c := by
  let s := fun i : ℕ => if i = 2 then c else if i = 3 then L else 1
  have pos (i : ℕ) : 0 < s i := by unfold s; split_ifs <;> omega
  let G : Logs := fun a => F (s a.1,s a.2.1,s a.2.2)
  have b : CyclicLogs G := fun i j k _ _ _ => u _ _ _ (pos i) (pos j) (pos k)
  exact deficit_split b

lemma nonnegative (B : Schedule) (l j : ℕ) (u : 0 < x) (v : 0 < y)
    (z : 3 ≤ L) (g : c+c = L+1) :
    0 ≤ curve (B.logs l j) L c x y := by
  have e := line_mid B l j u v 0 (c-1) (L-1) (by omega)
  dsimp only at e
  rw [Nat.sub_add_cancel (by omega : 1 ≤ c),Nat.sub_add_cancel (by omega : 1 ≤ L)] at e
  exact sub_nonneg.mpr e

open Corner (Edge)
lemma controlled (B : Schedule) (l j : ℕ) (z : 3 ≤ L) (g : c+c = L+1)
    (u : Edge L x) (v : Edge L y ∨ y = c) :
    curve (B.logs l j) L c x y ≤ delta (B.logs l j) L c := by
  have p : 0 < L := by omega
  have q : 0 < c := by omega
  rw [split_delta (B.rotation l j) p q]
  have a {x y : ℕ} (h : 0 < x) (k : 0 < y) := nonnegative B l j h k z g
  rcases u with rfl|rfl <;> rcases v with (rfl|rfl)|rfl <;>
    linarith only [a one_pos one_pos,a one_pos p,a p one_pos,a p p,a one_pos q,a p q,a q q]

#print axioms split_delta
#print axioms controlled

end YMCS.Marked.FiniteLevel.WindowTest
