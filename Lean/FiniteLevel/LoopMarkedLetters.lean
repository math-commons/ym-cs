import LoopMarkedTilt
import BoundSeries

/-!
# Linear scalar and diameter repricing of a positive-high-degree marked alphabet
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost
open Slice.BoundMarks (Live Letter)
variable {n : ℕ} {l : ℕ+} {M : Shape} {J : Type} {m H : ℝ}
    (s : Scale l m H) (P : Parameters)
    (p : J → Point (fine l M) 1)
    (A : Fin n → AbsoluteSeries.A (TwoFields.Key l M J))
    (q : Fin n → Site (fine l M)) (σ : ℝ)

def width (a : Letter l M J n) := BoundMarks.extent p q a / 2

def shift (a : Letter l M J n) :=
  σ * width p q a - rateOut s * BoundMarks.extent p q a

def letter : Input (Free l M) (Letter l M J n) Colour.Triple ℂ :=
  { BoundMarks.high s p A q with coeff := fun a =>
     (Real.exp (shift s p q σ a) : ℂ) * (BoundMarks.high s p A q).coeff a }

def rebate (a : Letter l M J n) : ℂ := Real.exp (-(σ * width p q a))

def costed :
    Ribbon (letter s p A q σ) (Slice.anchor l M) (TwoFields.whereAt p) σ where
  low := BoundMarks.external
  weight := rebate p q σ
  D := width p q
  L := BoundMarks.footprint p q
  nn a := div_nonneg (BoundMarks.extent_nonneg p q a) (by norm_num)
  diam := by
    intro a x hx y hy
    unfold width
    linarith [BoundMarks.fits p q a x hx y hy]
  pos := BoundMarks.keeps_high s p A q
  incl := BoundMarks.keeps_low p q
  paid := by
    intro a
    rw [rebate,Complex.norm_real,Real.norm_of_nonneg (Real.exp_pos _).le,← Real.exp_add,
      neg_add_cancel,Real.exp_zero]

lemma letter_term (v : J → ℂ) (X : Modes l M) (a : Letter l M J n) :
    (costed s p A q σ).eval v a * (letter s p A q σ).term P X a =
    TaylorLog.decorate BoundMarks.external v (BoundMarks.repay s p q) a *
      (BoundMarks.high s p A q).term P X a := by
  have eq : rebate p q σ a * (Real.exp (shift s p q σ a):ℂ) = BoundMarks.repay s p q a := by
    rw [rebate,← Complex.ofReal_mul,← Real.exp_add,shift,
      show -(σ*width p q a)+(σ*width p q a-rateOut s*BoundMarks.extent p q a)
          = -(rateOut s*BoundMarks.extent p q a) by ring]
    rfl
  simp only [Ribbon.eval,costed,TaylorLog.decorate,letter,Input.term,Complex.real_smul,← eq]
  ring!

lemma factor (a : Letter l M J n) :
    (letter s p A q σ).charge P a =
      Real.exp (shift s p q σ a)*(BoundMarks.high s p A q).charge P a := by
  simp only [Input.charge,letter,norm_mul,Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le,mul_assoc]

lemma charged (r : P.r = highRadius s) (a : Letter l M J n) :
    Real.exp (8*(((letter s p A q σ).S a).card + 1:ℝ)) * (letter s p A q σ).charge P a ≤
      Real.exp 8 * (Real.exp (σ * width p q a) * ‖entry a.2.val (A a.1)‖) := by
  have key : (BoundMarks.toll s p (q a.1)).val a.2.val =
      Real.exp (rateOut s*BoundMarks.extent p q a) := by
    simp only [BoundMarks.toll,RowSubstitution.w,BoundMarks.extent]
    unfold rateOut BoundMarks.positions
    congr 1
    field_simp
  have z := BoundMarks.charge_bound s P p A q r a
  rw [key] at z
  rw [factor,mul_left_comm]
  apply (mul_le_mul_of_nonneg_left z (Real.exp_pos (shift s p q σ a)).le).trans
  rw [mul_left_comm,← mul_assoc (Real.exp (shift s p q σ a)),← Real.exp_add,shift,sub_add_cancel]

#print axioms letter_term
#print axioms factor
#print axioms charged
end YMCS.Torus.WilsonLoop.Marked
