import WModeDates
/-! A one-sided tangent estimate converts the Gram lower bound to a squared-response lower bound. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open scoped InnerProductSpace
variable {N : Shape} {k : ℕ}

open Time.Separation
variable {S m : ℕ} {δ A B : ℝ} {X : Type} [Fintype X] {p : X → ℝ}

theorem avg2_tangent (w : ∀ x, 0 ≤ p x) (r : ∑ x, p x = 1)
    {G H : X → X → ℝ} (a : 0 < A) (b : A/2 ≤ avg2 p G)
    (e : ∀ x y, p x ≠ 0 → p y ≠ 0 → 3/2 * G x y ^2 - 4*(A^2/100) ≤ H x y) :
    A^2/4 ≤ avg2 p H := by
  let c := 3/2*(A^2/4) + 4*(A^2/100)
  have l (x y : X) (g : p x ≠ 0) (h : p y ≠ 0) :
      (3/2*A)*G x y - c ≤ H x y := by
    unfold c
    linarith only [sq_nonneg (G x y - A/2),e x y g h]
  refine le_trans ?_ (avg2_le w l)
  have v : avg2 p (fun x y => (3/2*A) * G x y - c) =
      (3/2*A)*avg2 p G - c := by
    conv_rhs => rhs;rw [← avg2_const r c]
    simp only [avg2,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  rw [v]
  unfold c
  nlinarith only [mul_le_mul_of_nonneg_left b a.le,sq_nonneg A]

variable {β : ℝ} {a : ℕ} {t : ℤ}

structure Match (N : Shape) (β : ℝ) (k a : ℕ) (t : ℤ) (A Q : ℝ) (x y : Plane.Base N) : Prop where
  local_pair : ‖kernel N β k a t (x-y) - ((3/2*Q^2:ℝ):ℂ)‖ ≤ A^2/100
  translated : ‖kernel N β k a t (x-y+halfSite N)‖ ≤ A^2/100
  middle : ‖kernel N β k a ((N 2).val/2) (x-y)‖ ≤ A^2/100
  other : ‖kernel N β k a ((N 2).val/2) (x-y+halfSite N)‖ ≤ A^2/100

lemma Match.bound {x y : Plane.Base N} {Q : ℝ} (m : Match N β k a t A Q x y) :
    3/2 * Q^2 - 4*(A^2/100) ≤ benefit N β k a t x y := by
  have l := (Complex.abs_re_le_norm _).trans m.local_pair
  rw [Complex.sub_re,Complex.ofReal_re] at l
  simp only [benefit,diff,Pi.sub_apply,Complex.sub_re]
  linarith only [(abs_le.mp l).1,(Complex.re_le_norm _).trans m.translated,
    (Complex.re_le_norm _).trans m.middle,(abs_le.mp ((Complex.abs_re_le_norm _).trans m.other)).1]

#print axioms Match.bound
#print axioms avg2_tangent

end YMCS.Torus.WilsonLoop.Profile.Quadrature.Reconstruction.Momentum
