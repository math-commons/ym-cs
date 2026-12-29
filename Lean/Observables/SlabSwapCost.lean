import SlabSwapSigned

/-!
# Normalized cost of swapping the slabs
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Finset Matrix Filter
open scoped Topology ComplexConjugate Classical ComplexOrder MatrixOrder
namespace YMCS.Marked.Padding
open Torus Torus.Rigid Torus.Bridge
open WilsonSlice TimeCycle Plane Strip
open Torus.Vacuum.Forest.Coupling
open Chart (dim height)
open LengthChange
variable {N : Shape} {a b j r s l n m t : ℕ} {β : ℝ} {k : ℤ}
variable {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
variable {F : AllMat (Row N) → Mat J} {p : 0 ≤ β} {h : Amplifies (fun z => z^l) F}

open Half Reversal LinkRP Cyclic XJ XJ.Match XJ.Match.Cross.Gram.Board
lemma price_positive (v : 0 ≤ β) (l a b s n : ℕ) : 0 ≤ price β l a b s n := by
  have u := change_bound v l a b s n (fun _ => 1) continuous_const
  simpa [LengthChange.avg,square,normalized v] using u

lemma swap_number {u v z : ℝ} (p : 0 < z) (y : 0 ≤ u*v/z^2-1) :
    |u*v-z^2| ≤ u*v*|u*v/z^2-1| := by
  have h := sub_nonneg.mp y
  rw [le_div_iff₀ (by positivity),one_mul] at h
  rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg y]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h y)
  field_simp

theorem square_swap (v : 0 ≤ β) (l a b m : ℕ) (e : t = s+1+(r+1+n))
    (f : Port a b r → ℂ) (c : Continuous f) :
    square (count a b t t) β l (swapRead e f) ≤
      4 * Padding.factor β l a b r s m * Padding.factor β l a b n m t *
        |price β l a b s n| * |square (count a b r r) β l f| := by
  have u := mass_pos v l a b t
  have q := mass_pos v l a b r
  have d := mass_pos v l a b m
  have h : 0 < mass β l a b s n := (strict_trace _ v _).2
  have j := swap_number h (price_positive v l a b s n)
  rw [squared v,squared v,Complex.div_ofReal_re,Complex.div_ofReal_re,
    abs_div,abs_of_pos q,Padding.factor,Padding.factor,LengthChange.price]
  refine (div_le_div_of_nonneg_right ((signed_swap v l a b e f c).trans
    (le_abs_self _)) u.le).trans ?_
  rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left j (by norm_num : (0:ℝ) ≤ 4)) (abs_nonneg _)) u.le).trans_eq ?_
  field_simp

#print axioms price_positive
#print axioms swap_number
#print axioms square_swap

end YMCS.Marked.Padding
