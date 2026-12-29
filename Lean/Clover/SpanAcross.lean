import SpanRows
/-!
# Control of the transverse curvature at short times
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

lemma horizontal {f g h : ℕ → ℝ}
    (a : Est u f L) (b : Est u g L) (d : Est u h L)
    (p : f 1+g 1-2*h 1 ≤ u) (q : f L+g L-2*h L ≤ u)
    (z : 3 ≤ L) (w : 1 ≤ t) (v : t ≤ 3) :
    f t+g t-2*h t ≤ 3*u := by
  have r := ray_le p q (by omega : 0 < L-1) (by omega : t-1 ≤ L-1)
  rw [show ray (f 1+g 1-2*h 1) (f L+g L-2*h L) (L-1) (t-1) =
      ray (f 1) (f L) (L-1) (t-1)+ray (g 1) (g L) (L-1) (t-1)-
      2*ray (h 1) (h L) (L-1) (t-1) by unfold ray; ring] at r
  linarith only [r,(a t w v).2,(b t w v).2,(d t w v).1]

lemma across (B : Schedule) (l j : ℕ) (z : 3 ≤ L) (g : c+c = L+1)
    (u : Edge L x) (w : 1 ≤ t) (v : t ≤ 3) :
    B.logs l j (t,x,1)+B.logs l j (t,x,L)-2*B.logs l j (t,x,c) ≤
      3*delta (B.logs l j) L c := by
  have p : 0 < L := by omega
  have q : 0 < c := by omega
  have r := u.pos p
  have low {n : ℕ} (e : Edge L n) :
      B.logs l j (n,x,1)+B.logs l j (n,x,L)-2*B.logs l j (n,x,c) ≤
        delta (B.logs l j) L c := by
    rw [B.rotation l j _ _ _ (e.pos p) r one_pos,
      B.rotation l j _ _ _ (e.pos p) r p,B.rotation l j _ _ _ (e.pos p) r q]
    exact controlled B l j z g e (Or.inl u)
  exact horizontal (estimates B l j z g u (.inl (.inl rfl)))
    (estimates B l j z g u (.inl (.inr rfl))) (estimates B l j z g u (.inr rfl))
    (low (.inl rfl)) (low (.inr rfl)) z w v

#print axioms across

end YMCS.Marked.FiniteLevel.WindowTest
