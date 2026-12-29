import LoopStepFlexBudget
import ContourIteration
/-!
# Variation at any signed stop on the thermal cap descent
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

namespace Step


namespace Thermal
open YMCS.Marked.FiniteLevel.Depth YMCS.Contour Real
variable {D : Data} {n i j : ℕ} {a : ℕ → ℝ} {C : ℝ}

/-- The same unmarked cap descent whose terminal trace pays the phase price. -/
structure Witness (D : Data) (n : ℕ) (a : ℕ → ℝ) (C : ℝ) : Prop extends Chain D n C a where
  price : D.T n ≤ exp (2*C*a n) * ‖D.Z n‖
  terminal_ne : D.Z n ≠ 0

namespace Witness

variable (w : Witness D n a C)
include w


theorem good (v : i ≤ n) : Good (direct D a) (exponential C a) i := by
  refine through w.real (make_budget w.margins) ?_ v
  change ‖D.original-D.Z 0‖ * exp (4*C*a 0) ≤ D.T 0
  apply (mul_le_mul_of_nonneg_right w.initial (exp_pos _).le).trans
  rw [mul_right_comm,← exp_add,show -4*C*a 0 + 4*C*a 0 = 0 by ring,exp_zero,one_mul]

theorem terminal : ‖D.Z n‖ ≤ 2 * ‖D.original‖ := by
  have s := relative_margin (D:=direct D a) w.real w.margins w.initial w.price w.terminal_ne
  change ‖D.original / D.Z n - 1‖ ≤ exp (-2*C*a n) at s
  have u : exp (-2*C*a n) ≤ 1/2 := by
    rw [show -2*C*a n = -(2*C*a n) by ring,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    linarith only [w.margins.size (i:=n) le_rfl,add_one_le_exp (2*C*a n)]
  have p := (abs_norm_sub_norm_le (D.original / D.Z n) (1:ℂ)).trans (s.trans u)
  rw [norm_one,norm_div] at p
  have k : 1/2 ≤ ‖D.original‖ / ‖D.Z n‖ := by linarith only [(abs_le.mp p).1]
  linarith only [(le_div_iff₀ (norm_pos_iff.mpr w.terminal_ne)).mp k]

theorem nonzero : D.original ≠ 0 := by
  have p := norm_pos_iff.mpr w.terminal_ne
  exact norm_pos_iff.mp (by linarith only [w.terminal,p])

theorem cools (v : i ≤ j) (u : j ≤ n) : a j ≤ a i := by
  induction j, v using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    have r := w.cool j u
    linarith only [r,ih (by omega),w.large (j+1) u]

theorem variation (v : i ≤ n) :
    D.T i ≤ 2 * exp (2*C*a i) * ‖D.original‖ := by
  have b := (w.good (i:=n) le_rfl).ratio i v
  change D.T i * exp (a n) ≤ exp (a i) * D.T n at b
  apply le_of_mul_le_mul_right _ (exp_pos (a n))
  refine b.trans ((mul_le_mul_of_nonneg_left
    (w.price.trans (mul_le_mul_of_nonneg_left w.terminal (exp_pos _).le)) (exp_pos _).le).trans ?_)
  have q : exp (a i + 2*C*a n) ≤ exp (2*C*a i + a n) := by
    rw [exp_le_exp]
    linarith only [mul_nonneg (show 0 ≤ 2*C-1 by linarith only [w.one])
      (sub_nonneg.mpr (w.cools v le_rfl))]
  rw [exp_add,exp_add] at q
  linarith only [mul_le_mul_of_nonneg_right q (norm_nonneg D.original)]

end Witness
end Thermal

end Step

#print axioms Step.Thermal.Witness.good
#print axioms Step.Thermal.Witness.terminal
#print axioms Step.Thermal.Witness.nonzero
#print axioms Step.Thermal.Witness.cools
#print axioms Step.Thermal.Witness.variation

end YMCS.Torus.WilsonLoop.Time
