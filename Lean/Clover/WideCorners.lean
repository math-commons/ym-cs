import WideSeed
/-!
# A common upper bound from the four cyclic corners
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


open Corner (Edge Within)

def Ends (F : Logs) (L : ℕ) (p z : ℝ) :=
  value F p (1,1,1) ≤ z ∧ value F p (1,1,L) ≤ z ∧ value F p (1,L,L) ≤ z ∧
  value F p (L,L,L) ≤ z

lemma Ends.vertex (w : Ends F L p z) (r : CyclicLogs F) (u : 0 < L)
    (i : Edge L t) (k : Edge L x) (m : Edge L y) :
    value F p (t,x,y) ≤ z := by
  rcases i with rfl | rfl <;> rcases k with rfl | rfl <;> rcases m with rfl | rfl
  · exact w.1
  · exact w.2.1
  · rw [turn r one_pos u one_pos]
    exact w.2.1
  · exact w.2.2.1
  · rw [turn r u one_pos one_pos,turn r one_pos u one_pos]
    exact w.2.1
  · rw [turn r u one_pos u,turn r u u one_pos]
    exact w.2.2.1
  · rw [turn r u u one_pos]
    exact w.2.2.1
  exact w.2.2.2

lemma interpolate (i : Within L t)
    (w : ∀ a, Edge L a → value (B.logs l j) p (a,x,y) ≤ z) :
    value (B.logs l j) p (t,x,y) ≤ z :=
  Corner.between (line p B l j x y) i.1 i.2 (w 1 (.inl rfl)) (w L (.inr rfl))

theorem Ends.upper (w : Ends (B.logs l j) L p z)
    (i : Within L t) (k : Within L x) (m : Within L y) :
    value (B.logs l j) p (t,x,y) ≤ z := by
  have q := i.1.trans_le i.2
  have u := B.rotation l j
  apply interpolate i
  intro s a
  rw [turn u (a.pos q) k.1 m.1]
  apply interpolate m
  intro v b
  rw [turn u (b.pos q) (a.pos q) k.1]
  exact interpolate k fun _ g => w.vertex u q g b a

#print axioms Ends.upper

end YMCS.Marked.FiniteLevel.WindowTest
