import SpanPin
/-!
# Transport the bounded-end estimate in either direction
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

lemma reflect (h : Rounds p q L ε) (v : 0 < L) : Rounds q p L ε := by
  intro i w
  have e : ray q p L i = ray p q L (L-i) := by
    unfold ray
    rw [Nat.cast_sub w]
    field_simp
    ring
  rw [e]
  exact h _ (by omega)

lemma pair (c : Rounds p q L ε)
    (a : 2*exp p ≤ C ∨ 2*exp q ≤ C) (u : 0 < L) (e : 0 ≤ ε)
    (s : 512*ε*C ≤ 1) (t : 1 ≤ C) (step : 4*|q-p| * C ≤ L) :
    |p-q| ≤ 100*ε := by
  rcases a with f|f
  · exact single c f u e s t step
  rw [abs_sub_comm]
  exact single (reflect c u) f u e s t (by rwa [abs_sub_comm])

lemma chain (a : Rounds p q L ε) (b : Rounds q z L ε)
    (k : 4*exp p ≤ C ∨ 4*exp q ≤ C ∨ 4*exp z ≤ C) (u : 0 < L) (e : 0 ≤ ε)
    (s : 512*ε*C ≤ 1) (t : 1 ≤ C)
    (l : 4*|q-p| * C ≤ L) (m : 4*|z-q| * C ≤ L) :
    |p-q| ≤ 100*ε ∧ |q-z| ≤ 100*ε := by
  have f : 512*ε ≤ 1 :=
    (le_mul_of_one_le_right (by positivity) t).trans s
  have near : 2*exp q ≤ C := by
    rcases k with g|g|g
    · have j := abs_le.mp (single a (by linarith only [g,t]) u e s t l)
      linarith only [g,increase (by linarith only [j,f] : q ≤ p+1/2)]
    · linarith only [g,t]
    · have j := abs_le.mp (pair b (.inr (by linarith only [g,t])) u e s t m)
      linarith only [g,increase (by linarith only [j,f] : q ≤ z+1/2)]
  exact ⟨pair a (.inr near) u e s t l,single b near u e s t m⟩

#print axioms chain

end YMCS.Marked.FiniteLevel.WindowTest
