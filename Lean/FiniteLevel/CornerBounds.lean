import CornerNormalize
/-!
# Four boxes bound all integral rectangles of smaller side lengths
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.Corner
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open FiveBox FiveBox.CapSignal
variable {B : Schedule} {l j t x y a b c i s n m r Q d : ℕ}
variable {U : Modes} {F : Logs} {p q u v ε : ℝ}
open Torus.ShortTrace (Padded)
open Ladder
variable {L : ℕ} {C z : ℝ} {w Z : ℕ → ℝ}

def Edge (L t : ℕ) : Prop := t = 1 ∨ t = L
def Within (L t : ℕ) : Prop := 0 < t ∧ t ≤ L

lemma Edge.pos (u : Edge L t) (p : 0 < L) : 0 < t := by rcases u with rfl | rfl <;> omega

def Three (F : Logs) (L : ℕ) (C : ℝ) :=
  value F L (1,1,1) ≤ C ∧ value F L (1,1,L) ≤ C ∧ value F L (1,L,L) ≤ C

lemma Three.vertex (w : Three F L C) (r : CyclicLogs F) (p : 0 < L) (c : 1 ≤ C)
    (i : Edge L t) (k : Edge L x) (m : Edge L y) :
    value F L (t,x,y) ≤ C := by
  rcases i with rfl | rfl <;> rcases k with rfl | rfl <;> rcases m with rfl | rfl
  · exact w.1
  · exact w.2.1
  · rw [turn r one_pos p one_pos]
    exact w.2.1
  · exact w.2.2
  · rw [turn r p one_pos one_pos,turn r one_pos p one_pos]
    exact w.2.1
  · rw [turn r p one_pos p,turn r p p one_pos]
    exact w.2.2
  · rw [turn r p p one_pos]
    exact w.2.2
  exact (at_top F p).trans_le c

theorem lower (B : Schedule) (l j : ℕ) (i : Within L t) (k : Within L x) (m : Within L y) :
    1 ≤ value (B.logs l j) L (t,x,y) := by
  have p := i.1.trans_le i.2
  have u := B.rotation l j
  apply one_before (line B l j L x y) i.1 i.2
  rw [turn u p k.1 m.1]
  apply one_before (line B l j L L x) m.1 m.2
  rw [turn u p p k.1]
  exact one_before (line B l j L L L) k.1 k.2 (at_top _ p).ge

lemma interpolate (i : Within L t)
    (w : ∀ a, Edge L a → value (B.logs l j) L (a,x,y) ≤ C) :
    value (B.logs l j) L (t,x,y) ≤ C :=
  between (line B l j L x y) i.1 i.2 (w 1 (.inl rfl)) (w L (.inr rfl))

theorem Three.upper (w : Three (B.logs l j) L C) (c : 1 ≤ C)
    (i : Within L t) (k : Within L x) (m : Within L y) :
    value (B.logs l j) L (t,x,y) ≤ C := by
  have p := i.1.trans_le i.2
  have u := B.rotation l j
  apply interpolate i
  intro s a
  rw [turn u (a.pos p) k.1 m.1]
  apply interpolate m
  intro v b
  rw [turn u (b.pos p) (a.pos p) k.1]
  exact interpolate k fun _ g => w.vertex u p c g b a

#print axioms Three.vertex
#print axioms lower
#print axioms Three.upper
end YMCS.Marked.FiniteLevel.Corner
