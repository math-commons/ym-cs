import JetCarryArc
/-!
# Prices for stationary terms and conditional corrections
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
variable {l : ℕ+} {τ : ℝ} {k : ℤ} {p : Setup l τ k}
    {M N : Shape} {β F a b c B : ℝ} {Y : Field M → ℝ} {A : Locations 2}
    {i : Fin 2} {f g : Field M → ℂ}
open YMCS.Curvature.Scales


def units (z β : ℝ) := β * (z*β)^3

lemma units_pos {z : ℝ} (hz : 0 < z) (h : 0 < β) : 0 < units z β := by
  unfold units
  positivity

lemma units_scale (l : ℕ+) (z β : ℝ) :
    units z β = (l.val:ℝ)^4 * units z (β/l.val) := by
  unfold units
  field_simp

def weight (b : ℝ) := 2 * exp 8 * b

lemma weight_pos (h : 0 < b) : 0 < weight b := by unfold weight; positivity

lemma correction_pos (p : Setup l τ k) : 0 < correctionPrice p := by
  have := p.room.scale
  unfold correctionPrice
  positivity

/-- Constants are chosen before specifying a separation or an input mesh. -/
structure Rule (p : Setup l τ k) where
  B : ℝ
  a : ℝ
  c : ℝ
  D : ℝ
  big : 1 ≤ B
  floor : 0 < a
  decay : 0 < c
  size : 0 < D
  block : 2 ≤ l.val
  four : Fourth p B a

namespace Rule
variable (r : Rule p) {z : ℝ}
lemma pos : 0 < r.B := zero_lt_one.trans_le r.big

def reserve := 4*r.B*(2*exp 8)*correctionPrice p*(l.val:ℝ)^4
def threshold := max 1 (max r.a r.reserve)
def mult (β : ℝ) := 1 + r.reserve/β
def leaf (z β : ℝ) := r.D * units z β * r.mult β
def K := 2*exp 8 * (r.D*(l.val:ℝ)^4*2)

lemma reserve_pos : 0 < r.reserve := by
  have := r.pos
  have := correction_pos p
  unfold reserve
  positivity

lemma threshold_one : 1 ≤ r.threshold := le_max_left _ _
lemma threshold_floor : r.a ≤ r.threshold := le_max_of_le_right (le_max_left _ _)
lemma threshold_reserve : r.reserve ≤ r.threshold := le_max_of_le_right (le_max_right _ _)

lemma mult_bounds (h : r.threshold ≤ β) : 1 ≤ r.mult β ∧ r.mult β ≤ 2 := by
  have b := r.threshold_reserve.trans h
  have t := r.reserve_pos.trans_le b
  have w := (div_le_one t).mpr b
  have u := div_nonneg r.reserve_pos.le t.le
  unfold mult
  constructor <;> linarith

lemma leaf_pos (hz : 0 < z) (h : r.threshold ≤ β) : 0 < r.leaf z β :=
  mul_pos (mul_pos r.size (units_pos hz (r.floor.trans_le (r.threshold_floor.trans h))))
    (zero_lt_one.trans_le (r.mult_bounds h).1)

lemma K_pos : 0 < r.K := by
  have := r.size
  unfold K
  positivity

lemma previous (h : r.threshold ≤ β/l.val) : r.threshold ≤ β := by
  have t := r.floor.trans_le (r.threshold_floor.trans h)
  have w : (1:ℝ) ≤ l.val := by exact_mod_cast l.pos
  exact h.trans ((le_mul_of_one_le_right t.le w).trans_eq (div_mul_cancel₀ _ (by positivity)))

lemma leaf_size (hz : 0 < z) (h : r.threshold ≤ β/l.val) :
    weight (r.leaf z β) ≤ r.K * units z (β/l.val) := by
  have t := units_pos hz (r.floor.trans_le (r.threshold_floor.trans h))
  rw [weight,leaf,units_scale l z β]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (r.mult_bounds (r.previous h)).2
    (mul_nonneg r.size.le (by positivity))) (by positivity : 0 ≤ 2*exp 8)).trans_eq ?_
  unfold K
  ring

/-- A share of the increase in the multiplier pays for the one new
defect, including the entire future stationary interval. -/
lemma step_mult (h : r.threshold ≤ β/l.val) :
    r.mult β + r.B * (2*exp 8*r.mult β * (correctionPrice p / (β/l.val))) *
      (l.val:ℝ)^4 ≤ r.mult (β/l.val) := by
  have t := r.floor.trans_le (r.threshold_floor.trans h)
  have u := r.floor.trans_le (r.threshold_floor.trans (r.previous h))
  have m := (r.mult_bounds (r.previous h)).2
  have v : (2:ℝ) ≤ l.val := by exact_mod_cast r.block
  have g := r.reserve_pos
  calc
    _ ≤ r.mult β + r.B * (2*exp 8*2 * (correctionPrice p / (β/l.val))) * (l.val:ℝ)^4 := by
      have := r.pos
      have := correction_pos p
      gcongr
    _ = 1 + (r.reserve/β) * (1+(l.val:ℝ)/2) := by
      unfold mult reserve
      field_simp
      ring
    _ ≤ 1 + (r.reserve/β) * (l.val:ℝ) := by gcongr; linarith
    _ = _ := by rw [mult,div_div_eq_mul_div,mul_div_right_comm]

#print axioms step_mult
#print axioms leaf_size
end Rule
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
