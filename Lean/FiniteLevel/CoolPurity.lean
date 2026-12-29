import CoolGrid
import PinLengths
/-!
# Convergence of the two signed readings at each fixed doubled time
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Matrix Finset
open scoped Topology Classical ComplexConjugate MatrixOrder ComplexOrder
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus Torus.Bridge Torus.Bridge.Strip WilsonSlice

namespace Wall
variable {X G J : Type} [Fintype J] [TopologicalSpace X] [TopologicalSpace G]

open Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open CapSignal
variable {l n m r M : ℕ} {C : ℝ} {P : Period → ℝ}
lemma long_raw (B : Schedule) (p : 0 < M) (l n j : ℕ) :
    Thin.raw 1 l (B.mesh j (panel n M)) =
      exp (2 * B.logs l j (panel n M) - B.logs l j (panel n (2*M))) := by
  rw [Thin.raw,Slab.rawMoment,dif_pos (by decide : 0 < 2),long_copy B p,
    Nat.cast_ofNat,← Real.exp_neg,neg_sub]
  rfl

def later (B : Schedule) (l n M j : ℕ) :=
  CapSignal.part B l n M j ^ 2 / CapSignal.part B l n (2*M) j

theorem later_limit (B : Schedule) (a : Even B.H) (q : 0 < M) (n : ℕ) (p : Candidate 1 l P) :
    Tendsto (later B l n M) atTop
      (𝓝 (Thin.reading (Five.box P (scale B n)) (stretch M n))) := by
  have w := (Thin.raw_limit p one_pos B.pos (scale_pos B n)
    (stretch_pos q n)).comp (long_limit B q n)
  have u := (((box_limit B a l (panel n M)).const_mul 2).sub
    (box_limit B a l (panel n (2*M)))).rexp
  rw [mul_zero,sub_zero,Real.exp_zero] at u
  have v := w.mul u
  rw [mul_one] at v
  apply v.congr'
  filter_upwards [part_positive B a l n M,part_positive B a l n (2*M)] with j h k
  simp only [Function.comp_apply,long_raw B q,← Real.exp_add]
  convert show exp (2*CapSignal.logs B l j (panel n M) -
    CapSignal.logs B l j (panel n (2*M))) = later B l n M j from ?_ using 1
  · congr 1
    ring
  change exp (2*log (CapSignal.part B l n M j) - log (CapSignal.part B l n (2*M) j)) = _
  rw [Real.exp_sub,two_mul,Real.exp_add,Real.exp_log h,Real.exp_log k,later,sq]

theorem later_read {i : ℕ} (h : ∃ᶠ j in atTop, chilled l n m j i C) (p : Candidate 1 l P) :
    Thin.reading (Five.box P (scale (regularGrid m) n)) (stretch (2^i) n) ≤ C := by
  refine le_of_tendsto_of_frequently
    (later_limit _ (grid_even m) (by positivity : 0 < 2^i) n p) ?_
  apply (h.and_eventually (part_positive _ (grid_even m) l n (2*2^i))).mono
  rintro j ⟨u,w⟩
  rw [chilled,pow_succ' 2 i] at u
  exact (div_le_iff₀ w).mpr u.le

#print axioms long_raw
#print axioms later_limit
#print axioms later_read

end Wall
end FiveBox
end YMCS.Marked.FiniteLevel
