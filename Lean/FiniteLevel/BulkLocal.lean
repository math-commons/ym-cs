import BulkWords
/-!
# Normalized traces of short free walks are exactly independent of the periods
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace LocalDet
open Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexConjugate
open WilsonFree
variable {N : Shape}

open LatticePaths

namespace BulkFree

lemma walk_support (a b : State N) (w : List Dir) (h : walk N w a b ≠ 0) :
    (links (1:Field N)).endAt a.1 w = b.1 := by
  induction w generalizing a with
  | nil =>
    have e : a = b := by
      by_contra v
      exact h (one_apply_ne v)
    subst b
    simp [Links.endAt]
  | cons d w ih =>
    rw [extend_walk,mul_apply] at h
    obtain ⟨u,_,p⟩ := exists_ne_zero_of_sum_ne_zero h
    obtain ⟨t,v⟩ := mul_ne_zero_iff.mp p
    have e : a.1 + (links (1:Field N)).shift d = u.1 := by
      rcases d with ⟨i,s⟩
      cases s
      · change trans N i a u ≠ 0 at t
        rw [WilsonFree.trans,of_apply] at t
        split at t
        next r => exact congrArg Prod.fst r
        contradiction
      · change star (trans N i) a u ≠ 0 at t
        rw [backward] at t
        split at t
        next r =>
          subst a
          change u.1 + Pi.single i 1 + -Pi.single i 1 = u.1
          simp
        contradiction
    rw [Links.start,e]
    exact ih u v

def spanOK (N : Shape) (r : ℕ) := ∀ i, r < (N i).val

def size (N : Shape) : ℝ := Fintype.card (State N)
def average (A : Kernel N) := A.trace.re / size N

lemma size_positive (N : Shape) : 0 < size N := by
  unfold size
  exact_mod_cast Fintype.card_pos

lemma avg_id (N : Shape) : average (1:Kernel N) = 1 := by
  unfold average
  rw [trace_one,Complex.natCast_re]
  exact div_self (size_positive N).ne'

lemma quiet (w : List Dir) (h : spanOK N w.length) (q : ¬(links (1:Field N)).balanced w) :
    average (walk N w) = 0 := by
  have e : (walk N w).trace = 0 :=
    sum_eq_zero fun i _ => by
      by_contra b
      exact q (short_balanced (walk_support i i w b) h)
  rw [average,e,Complex.zero_re,zero_div]

theorem same_walk {M : Shape} (w : List Dir) (h : spanOK N w.length) (k : spanOK M w.length) :
    average (walk N w) = average (walk M w) := by
  by_cases b : (links (1:Field N)).balanced w
  · have t : (links (1:Field M)).balanced w := b
    rw [loop_one w b,loop_one w t,avg_id,avg_id]
  · have t : ¬(links (1:Field M)).balanced w := b
    rw [quiet w h b,quiet w k t]

end BulkFree

end LocalDet

#print axioms LocalDet.BulkFree.walk_support
#print axioms LocalDet.BulkFree.size_positive
#print axioms LocalDet.BulkFree.avg_id
#print axioms LocalDet.BulkFree.quiet
#print axioms LocalDet.BulkFree.same_walk

end FiveBox
end YMCS.Marked.FiniteLevel
