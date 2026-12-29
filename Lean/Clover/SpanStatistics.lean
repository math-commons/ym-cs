import SpanIntercept
/-!
# Coarse entropy control without separate bounds on the three edges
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

def mix (L : ℕ) (a b c : ℝ) := (L:ℝ)^2*a + L*b + c

lemma mix_le {a b c d g h : ℝ} (L : ℕ) (i : a ≤ d) (j : b ≤ g) (k : c ≤ h) :
    mix L a b c ≤ mix L d g h := by
  unfold mix
  gcongr

lemma mix_same (L : ℕ) (d : ℝ) : mix L d d d = mass L * d := by
  unfold mix mass
  ring

structure Counts (L : ℕ) (C ε p q z : ℝ) : Prop where
  p_nn : 0 ≤ p
  q_nn : 0 ≤ q
  z_nn : 0 ≤ z
  low : mass L * C ≤ mix L p q z
  high : mix L p q z ≤ mass L * (C+ε)

lemma counts (B : Schedule) (l j : ℕ) (k : 3 ≤ L) (g : c+c = L+1) :
    Counts L (number (B.logs l j) L) (delta (B.logs l j) L c)
      (logCount (B.logs l j) 1 1) (logCount (B.logs l j) 1 L) (logCount (B.logs l j) L L) := by
  have u : Edge L 1 := .inl rfl
  have v : Edge L L := .inr rfl
  have d {x y : ℕ} (a : Edge L x) (b : Edge L y) := fits_log B l j k g a b
  refine ⟨(B.positive_line l j _ _).1,(B.positive_line l j _ _).1,
    (B.positive_line l j _ _).1,?_,?_⟩
  · rw [average (B.rotation l j) k]
    exact mix_le L (sub_nonneg.mp (d u u).1) (sub_nonneg.mp (d u v).1) (sub_nonneg.mp (d v v).1)
  · rw [mul_add,average (B.rotation l j) k,← mix_same]
    have h := mix_le L (d u u).2 (d u v).2 (d v v).2
    unfold mix at *
    linarith only [h]

lemma Counts.some (h : Counts L C ε p q z) :
    p ≤ C+ε ∨ q ≤ C+ε ∨ z ≤ C+ε := by
  by_contra! e
  have t := mix_le L e.1.le e.2.1.le (le_refl (C+ε))
  have a := h.high
  rw [← mix_same] at a
  unfold mix at a t
  linarith only [a,t,e.2.2]

lemma Counts.all (h : Counts L C ε p q z) (k : 3 ≤ L) :
    p ≤ mass L * (C+ε) ∧ q ≤ mass L * (C+ε) ∧ z ≤ mass L * (C+ε) := by
  have g : (1:ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  have a := le_mul_of_one_le_left h.p_nn (one_le_pow₀ g (n:=2))
  have b := le_mul_of_one_le_left h.q_nn g
  have t := h.high
  unfold mix at t
  refine ⟨?_,?_,?_⟩ <;> linarith only [a,b,t,h.p_nn,h.q_nn,h.z_nn]

#print axioms counts
#print axioms Counts.some
#print axioms Counts.all

end YMCS.Marked.FiniteLevel.WindowTest
