import TimeSpatial
import TemporalSquare
/-!
# The exact effective-integral comparison for each temporal cost
-/
set_option autoImplicit false
noncomputable section
open Filter Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel
namespace FiveBox
open Torus

open Finset

namespace Decimation
open MeasureTheory
variable {M : Shape}

open Torus.Bridge.Chart

theorem twice_dim (t x y : ℕ) (p : 0 < t) :
    twice (dim t x y) = dim (2*t) x y := by
  funext i
  apply Subtype.ext
  fin_cases i
  · change 1*(length x).val = (length x).val
    rw [one_mul]
  · change 1*(length y).val = (length y).val
    rw [one_mul]
  change 2*max 1 t = max 1 (2*t)
  omega

def difference (M : Shape) (β : ℝ) (k : ℤ) :=
  log ‖∫ Q, effective β k Q ∂prior M‖ - log ‖∫ Q, density β k Q ∂prior M‖

theorem difference_eq (M : Shape) {β : ℝ} (a : 0 ≤ β) (k : ℤ) :
    difference M β k = log (Z (twice M) β k).re - log (Z M β k).re := by
  have h (N : Shape) : ‖Z N β k‖ = (Z N β k).re := by
    conv_lhs => rw [(strict_trace N a k).1]
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (strict_trace N a k).2]
  rw [difference,← actual]
  change log ‖Z (twice M) β k‖ - log ‖Z M β k‖ = _
  rw [h,h]

variable (B : Schedule) (l j : ℕ) {t x y : ℕ}

def bill (t x y : ℕ) :=
  difference (dim (t*B.count j) (x*B.count j) (y*B.count j)) (beta 1 (B.spacing j)) l

lemma bill_log (a : 0 < t) (b : 0 < x) (c : 0 < y) :
    bill B l j t x y = B.logs l j (2*t,x,y) - B.logs l j (t,x,y) := by
  have g := B.spacing_pos j
  rw [bill,difference_eq _ (by unfold beta; positivity),
    twice_dim _ _ _ (Nat.mul_pos a (B.count_pos j)),← Nat.mul_assoc,
    B.log_eq l j (by positivity),B.log_eq l j a,Schedule.panelLog,Schedule.panelLog,
    B.side_exact _ b,B.side_exact _ c]
  rfl

theorem comparison (b : 0 < x) (c : 0 < y) :
    timeLoss (B.logs l j) x y = bill B l j 2 x y - 2*bill B l j 1 x y := by
  rw [bill_log _ _ _ (by decide) b c,bill_log _ _ _ (by decide) b c,
    Nat.mul_one,show 2*2=(4:ℕ) by decide,timeLoss]
  ring

end Decimation

#print axioms Decimation.twice_dim
#print axioms Decimation.difference_eq
#print axioms Decimation.bill_log
#print axioms Decimation.comparison

end FiveBox
end YMCS.Marked.FiniteLevel
