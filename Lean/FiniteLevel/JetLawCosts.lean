import ParityFlowInputs
import ParityRefineSign
/-!
# Uniform prices for each family of contributions
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
namespace Linked
variable (t : Linked r X ρ initial h)

open Torus.ParityClover Torus.ParityClover.Flow
variable (q : t.Readings) (v : t.Expansions)

def bill (i : Fin (h.n+1)) :=
  r.passed*z*(h.x i^2*exp (-(r.c*h.x i))) + r.direct*z*(h.x i^5*exp (-(r.c*h.x i)))

def excess (i : Fin (h.n+1)) :=
  r.meanPrice*z^2*(h.x i*exp (-(r.c*h.x i))) + r.pairPrice*z^2*(h.x i^4*exp (-(r.c*h.x i)))

lemma bill_at (i : Fin (h.n+1)) : testsPrice (t.tests i) ≤ bill (r:=r) (h:=h) i := by
  rw [bill,t.ratio_eq]
  exact add_le_add ((t.edge i).w.shift_scalar (t.edge i).d) ((t.edge i).w.pair_scalar (t.edge i).d)

lemma excess_at (i : Fin (h.n+1)) :
    (t.tests i).meanError + (t.tests i).pairError ≤ excess (r:=r) (h:=h) i := by
  rw [excess,t.ratio_eq]
  exact add_le_add ((t.edge i).w.mean_error (t.edge i).d (t.onInput i) (t.priorBond i))
    ((t.edge i).w.pair_error (t.edge i).d (t.onInput i) (t.priorBond i))

include t

theorem bill_sum : ∑ i, bill (r:=r) (h:=h) i ≤ allCost r*z := by
  have m := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps r.decay 1)
    (mul_pos r.passed_pos t.positive).le
  have n := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps r.decay 4)
    (mul_pos r.direct_pos t.positive).le
  rw [mul_sum] at m n
  have u := add_le_add m n
  rw [← sum_add_distrib] at u
  exact u.trans_eq (by unfold allCost; ring)

theorem bill_tail (ha : 0 ≤ a) :
    ∑ i ∈ (h.window a)ᶜ, bill (r:=r) (h:=h) i ≤ outsideCost r*a*z := by
  have m := mul_le_mul_of_nonneg_left (outside h.physical.steps r.decay ha 0)
    (mul_pos r.passed_pos t.positive).le
  have n := mul_le_mul_of_nonneg_left (outside h.physical.steps r.decay ha 3)
    (mul_pos r.direct_pos t.positive).le
  rw [mul_sum] at m n
  have u := add_le_add m n
  rw [← sum_add_distrib] at u
  exact u.trans_eq (by unfold outsideCost; ring)

omit t in
theorem excess_sum : ∑ i, excess (r:=r) (h:=h) i ≤ splitCost r*z^2 := by
  have m := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps r.decay 0)
    (mul_nonneg r.meanPrice_pos.le (sq_nonneg z))
  have n := mul_le_mul_of_nonneg_left (fin_scales h.physical.steps r.decay 3)
    (mul_nonneg r.pairPrice_pos.le (sq_nonneg z))
  rw [mul_sum] at m n
  have u := add_le_add m n
  simp only [Nat.zero_add,pow_one,← sum_add_distrib] at u
  exact u.trans_eq (by unfold splitCost; ring)

#print axioms bill_at
#print axioms bill_sum
#print axioms bill_tail
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
