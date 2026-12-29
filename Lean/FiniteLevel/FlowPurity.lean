import FlowDichotomy
/-!
# The derivative of the purity is the signed local energy contrast times the purity
-/
set_option autoImplicit false
noncomputable section
open Filter Real MeasureTheory Finset
open scoped Topology Classical ComplexConjugate ComplexOrder
namespace YMCS.Marked.FiniteLevel.Flow
open Torus Torus.ObservationGrid Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
open FiveBox FiveBox.CapSignal
open InfiniteBox.FiniteRead.Fusion InfiniteBox.FiniteRead.Fusion.Strong.Eight
open Stencil
variable {N M : Shape} {β x y C δ : ℝ} {k : ℤ} {l n m r j : ℕ} {P : Period → ℝ}

open FiveBox.LocalDet

def knob (j : ℕ) (x : ℝ) := base j * exp x
def weight (k : ℤ) (n m j : ℕ) (x : ℝ) := exp (-board k n m j (knob j x))
def contrast (k : ℤ) (n m j : ℕ) (x : ℝ) := scaleCost k n m j (knob j x)
def tested (k : ℤ) (n m j : ℕ) (x : ℝ) :=
  weight k n m j x * (1 + contrast k n m j x)

lemma knob_pos (j : ℕ) (x : ℝ) : 0 < knob j x := mul_pos (base_pos j) (exp_pos x)
lemma span_pos : 0 < log 2 := Real.log_pos (by norm_num)

lemma knob_in (h : x ∈ Set.Icc 0 (log 2)) (j : ℕ) : PeriodBand j (knob j x) := by
  refine ⟨le_mul_of_one_le_right (base_pos _).le (Real.one_le_exp_iff.mpr h.1),?_⟩
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left ((Real.exp_le_exp.mpr h.2).trans_eq (Real.exp_log two_pos))
    (base_pos _).le

theorem weight_response (k : ℤ) (n m j : ℕ) (x : ℝ) :
    HasDerivAt (weight k n m j) (-(weight k n m j x * contrast k n m j x)) x := by
  rw [← mul_neg]
  exact (scale_derivative k (regularGrid m) n (j+1) (base_pos j) x).neg.exp

lemma weight_cont (k : ℤ) (n m j : ℕ) : Continuous (weight k n m j) :=
  continuous_iff_continuousAt.mpr fun x => (weight_response _ _ _ _ x).continuousAt

lemma contrast_cont (k : ℤ) (n m j : ℕ) : Continuous (contrast k n m j) := by
  have t (N : Shape) : Continuous (fun x => energySum k N (knob j x)) := by
    simp_rw [show energySum k N = fun β => -Stencil.slope N k β by
      funext β; simp only [negative,neg_neg]]
    refine Continuous.neg (continuous_iff_continuousAt.mpr fun x => ?_)
    exact (slope_cont N k (knob_pos j x)).comp (f:=knob j) (continuousAt_const.mul Real.continuous_exp.continuousAt)
  have e (B : FiveBox.Schedule) (r : ℕ) (β : ℝ) :
      response k B n r β = β * (energySum k (B.lattice (panel n 2) r) β -
        2*energySum k (B.lattice (panel n 1) r) β) := by
    rw [origin,origin,copies,response,volume]
    ring
  unfold contrast scaleCost
  simp_rw [e]
  exact (continuous_const.mul Real.continuous_exp).mul ((t _).sub (continuous_const.mul (t _)))

lemma tested_cont (k : ℤ) (n m j : ℕ) : Continuous (tested k n m j) :=
  (weight_cont _ _ _ _).mul (continuous_const.add (contrast_cont _ _ _ _))

#print axioms knob_in
#print axioms weight_response
#print axioms weight_cont
#print axioms contrast_cont
#print axioms tested_cont

end YMCS.Marked.FiniteLevel.Flow
