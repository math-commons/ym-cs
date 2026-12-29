import SpanChain
/-!
# Telescoping the three edge intercepts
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

def mass (L : ℕ) : ℝ := (L:ℝ)^2 + L + 1
def number (F : Logs) (L : ℕ) :=
  ((L:ℝ)^3 * F (1,1,1)-F (L,L,L))/((L:ℝ)^3-1)

lemma edge_eq (F : Logs) (z : 3 ≤ L) (x y : ℕ) :
    ((L:ℝ)-1)*edgeLog F L x y = L*F (1,x,y)-F (L,x,y) := by
  have q : (1:ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have v : (L:ℝ)-1 ≠ 0 := sub_ne_zero.mpr q.ne'
  unfold edgeLog intercept ray
  rw [Nat.cast_sub (by omega : 1 ≤ L),Nat.cast_one]
  field_simp
  ring

lemma average (b : CyclicLogs F) (z : 3 ≤ L) :
    mass L * number F L =
      (L:ℝ)^2 * edgeLog F L 1 1 + (L:ℝ)*edgeLog F L 1 L + edgeLog F L L L := by
  have q : (1:ℝ) < L := by exact_mod_cast (by omega : 1 < L)
  have w : (L:ℝ)^3-1 ≠ 0 := sub_ne_zero.mpr (one_lt_pow₀ q (by decide : 3 ≠ 0)).ne'
  have p : 0 < L := by omega
  have a := edge_eq F z 1 1
  have c := edge_eq F z 1 L
  have d := edge_eq F z L L
  rw [b L 1 1 p one_pos one_pos,b 1 L 1 one_pos p one_pos] at a
  rw [b L 1 L p one_pos p,b L L 1 p p one_pos] at c
  have h : ((L:ℝ)^3-1)*number F L = (L:ℝ)^3*F (1,1,1)-F (L,L,L) :=
    mul_div_cancel₀ _ w
  apply mul_left_cancel₀ (sub_ne_zero.mpr q.ne')
  unfold mass
  linear_combination h - (L:ℝ)^2*a - (L:ℝ)*c - d

lemma base (B : Schedule) (l j : ℕ) (z : 3 ≤ L) (g : c+c = L+1) :
    -delta (B.logs l j) L c ≤ number (B.logs l j) L := by
  have t := average (B.rotation l j) z
  have e {x y : ℕ} (a : Edge L x) (b : Edge L y) :
      -delta (B.logs l j) L c ≤ edgeLog (B.logs l j) L x y := by
    linarith only [(fits_log B l j z g a b).2,(B.positive_line l j x y).1]
  have u : Edge L 1 := .inl rfl
  have v : Edge L L := .inr rfl
  apply le_of_mul_le_mul_left _ (show 0 < mass L by unfold mass; positivity)
  rw [t]
  unfold mass
  linarith only [mul_le_mul_of_nonneg_left (e u u) (sq_nonneg (L:ℝ)),
    mul_le_mul_of_nonneg_left (e u v) (Nat.cast_nonneg (α:=ℝ) L),e v v]

#print axioms average
#print axioms base

end YMCS.Marked.FiniteLevel.WindowTest
