import LoopTimeConvex
/-!
# The whole shifted Wilson Gram matrix is discretely convex in the positive order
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

variable {ι : Type} [Fintype ι] {β : ℝ} (l : ℕ) (C : ℕ → Spatial N)
variable (W : ι → Tape ℤ) {R : ℤ}

def cross (β : ℝ) (l : ℕ) (C : ℕ → Spatial N) (W : ι → Tape ℤ) (t : ℤ) (i j : ι) :=
  pair β l C (W j) (move t (W i))

def quad (D : ι → ι → ℂ) (z : ι → ℂ) :=
  ∑ i, ∑ j, z i * conj (z j) * D i j

omit [Fintype ι] in
lemma cross_eq (i j : ι) (x y s : ℤ) :
    pair β l C (move y (W j)) (move s (move x (W i))) =
    cross β l C W (x+y+s) i j := by
  rw [move_move,pair_move,cross,add_assoc,add_left_comm x]

theorem cross_positive (a : EvenBox N) (b : 1 ≤ β) (q : ∀ i, Room N (W i) R)
    {t : ℤ} (p : |t| ≤ R) : LinkRP.formPositive (cross β l C W t) := by
  rw [abs_le] at p
  have s (i) := q i (t / 2) (abs_le.mpr (by omega))
  have k := even_odd_form l C a b _ s (d:=t%2) (by omega)
  simp only [cross_eq,show t/2+t/2+t%2=t by omega] at k
  exact k

theorem cross_mid (a : EvenBox N) (b : 1 ≤ β) (q : ∀ i, Room N (W i) R)
    (z : ι → ℂ) {t h : ℤ} (p : |t| ≤ R) (u : |t+h+h| ≤ R) :
    2 • quad (cross β l C W (t+h)) z ≤
      quad (cross β l C W t) z + quad (cross β l C W (t+h+h)) z := by
  rw [abs_le] at p u
  let m := t/2
  let S : ι ⊕ ι → Tape ℤ := Sum.elim (fun i => move m (W i)) (fun i => move (m+h) (W i))
  have d (i : ι ⊕ ι) : Front N (S i) := by
    cases i with
    | inl i => exact q i m (abs_le.mpr (by dsimp [m]; omega))
    | inr i => exact q i (m+h) (abs_le.mpr (by dsimp [m]; omega))
  have k := even_odd_form l C a b S d (d:=t%2) (by omega) (Sum.elim z (-z))
  simp only [Fintype.sum_sum_type,S,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,map_neg,
    neg_mul,mul_neg,cross_eq,show m+m+t%2=t by dsimp [m]; omega,
    show m+(m+h)+t%2=t+h by dsimp [m]; omega,
    show m+h+m+t%2=t+h by dsimp [m]; omega,
    show m+h+(m+h)+t%2=t+h+h by dsimp [m]; omega,
    sum_neg_distrib,sum_add_distrib] at k
  rw [← sub_nonneg]
  refine k.trans_eq ?_
  unfold quad
  rw [two_smul]
  abel

#print axioms cross_eq
#print axioms cross_positive
#print axioms cross_mid

end YMCS.Torus.WilsonLoop.Time
