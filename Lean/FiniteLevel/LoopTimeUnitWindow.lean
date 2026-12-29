import LoopTimeSlabMatrix
/-!
# Quantitative finite-window bounds for one-step slab energy
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace UnitTime

variable {β : ℝ} (l : ℕ) (C : ℕ → Spatial N) {w : Tape ℤ} {u n : ℕ}

def Space (N : Shape) (w : Tape ℤ) (u n : ℕ) := Window N w u (2*n+4)

lemma offset_range (i : Slots u) : 0 ≤ offset i ∧ offset i < 2*(u:ℤ) := by
  have p := i.1.isLt
  unfold offset
  split <;> omega

lemma Space.front (h : Space N w u n) (i : Slots u) {d : ℤ}
    (p : 0 ≤ d) (q : d ≤ ((n:ℤ)+1)*u) : Front N (move d (superposition w i)) := by
  rw [superposition,move_move]
  intro x e
  obtain ⟨v,k,rfl⟩ := List.mem_map.mp e
  obtain ⟨m,j⟩ := h.2 v k
  obtain ⟨a,b⟩ := offset_range i
  change 0 ≤ v.1 + (offset i + d) ∧ v.1 + (offset i+d) + (v.1 + (offset i+d)) < _
  push_cast at j
  rw [add_mul,one_mul] at q
  ring_nf at j
  omega

lemma Space.front_first (h : Space N w u n) (i : Slots u) :
    Front N (superposition w i) := by
  simpa using h.front i (d:=0) le_rfl (by positivity)

lemma Space.front_next (h : Space N w u n) (i : Slots u) :
    Front N (move 1 (superposition w i)) := by
  have p := i.1.isLt
  exact h.front i zero_le_one (one_le_mul_of_one_le_of_one_le (by omega) (by omega))

lemma Space.front_response (h : Space N w u n) (i : Slots u × Bool) :
    Front N (response w i) := by
  rw [response]
  split
  · exact h.front_next _
  rw [move_zero]
  exact h.front_first _

lemma window_convex (a : EvenBox N) (b : 1 ≤ β) (h : Space N w u n)
    (k : ℕ) (p : k+2 ≤ n*u) :
    let K := gram u (channel β l C w)
    2 • K (k+1) ≤ K k + K (k+2) := by
  let t : Fin 2 → ℤ := ![(k:ℤ)/2,(k:ℤ)/2+1]
  have q (j : Fin 2) (i : Slots u) : Front N (move (t j) (superposition w i)) := by
    have r : (k:ℤ)+2 ≤ (n:ℤ)*u := by exact_mod_cast p
    apply h.front
    · fin_cases j <;> simp [t] <;> omega
    rw [add_mul,one_mul]
    fin_cases j <;> simp [t] <;> omega
  have s := gram_form l C a b (d:=(k:ℤ)%2) (by omega) t q ![1,-1]
  simp only [Fin.sum_univ_two,t,Matrix.cons_val_zero,Matrix.cons_val_one,map_one,map_neg,
    neg_mul,mul_neg,one_mul,neg_neg] at s
  rw [show (k:ℤ)/2 + k/2 + k%2 = k by omega,
    show (k:ℤ)/2 + (k/2+1) + k%2 = k+1 by omega,
    show (k:ℤ)/2+1 + k/2 + k%2 = k+1 by omega,
    show (k:ℤ)/2+1 + (k/2+1) + k%2 = k+2 by omega] at s
  rw [← sub_nonneg]
  refine s.trans_eq ?_
  rw [two_smul]
  abel

theorem finite_floor (a : EvenBox N) (b : 1 ≤ β) (h : Space N w u n) :
    -4 ≤ (n:ℝ) * (energy u (channel β l C w)).re := by
  let K := gram u (channel β l C w)
  have q := convex_slope (fun k : ℕ => K k) (n*u) (fun k p => by
    push_cast
    exact window_convex l C a b h k p)
  have e := (Complex.le_def.mp q).1
  simp only [nsmul_eq_mul,Nat.cast_mul,Nat.cast_zero,Nat.cast_one,Complex.sub_re,
    Complex.mul_re,Complex.mul_im,Complex.natCast_re,Complex.natCast_im,
    zero_mul,mul_zero,sub_zero,add_zero] at e
  have r : 0 ≤ (K 0).re :=
    (Complex.nonneg_iff.mp (reflection_norm _ _ _ _ _ a b h.front_first)).1
  have m : (K (n*u:ℕ)).re ≤ 4 :=
    (Complex.re_le_norm _).trans ((gram_bound _ _ zero_le_one
      (fun _ => pair_le β l C a _ _) _).trans_eq (by norm_num))
  change -4 ≤ (n:ℝ) * ((u:ℂ) * (K 0 - K 1)).re
  rw [← Complex.ofReal_natCast,Complex.re_ofReal_mul,Complex.sub_re]
  push_cast at m
  linarith only [e,r,m]

end UnitTime

#print axioms UnitTime.offset_range
#print axioms UnitTime.Space.front
#print axioms UnitTime.Space.front_first
#print axioms UnitTime.Space.front_next
#print axioms UnitTime.Space.front_response
#print axioms UnitTime.window_convex
#print axioms UnitTime.finite_floor

end YMCS.Torus.WilsonLoop.Time
