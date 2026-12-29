import RootDiameter

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution WilsonFree

open YMCS.Degrees

open YMCS.RootCount
variable {m H : ℝ} (s : Scale l m H)


/-- Keep the root label. Two distinct occurrences may have the same
support or even the same multi-index. -/
abbrev Label (l : ℕ+) (M : Shape) :=
  {a : RootIndex l M × (Slot l M →₀ ℕ) // surplus a.1 < deg a.2}

def powerAt (a : Label l M) := deg a.val.2 - surplus a.val.1

lemma surplus_kind (i : RootIndex l M) : surplus i = 0 ∨ surplus i = 2 := by
  cases i <;> simp [surplus]

lemma power_pos (a : Label l M) : 1 ≤ powerAt a := Nat.sub_pos_of_lt a.property

lemma relations (a : Label l M) :
    deg a.val.2 = powerAt a + surplus a.val.1 ∧
    (deg a.val.2 = powerAt a ∨ deg a.val.2 = powerAt a + 2) := by
  have h := a.property
  have t := surplus_kind a.val.1
  unfold powerAt
  omega

def highRadius (s : Scale l m H) := scaleHigh s / Real.exp 8

def weightLoss (s : Scale l m H) := Real.exp 16 * max 1 ((scaleHigh s)^2)⁻¹

lemma highRadius_pos : 0 < highRadius s := div_pos (positive_high s) (Real.exp_pos _)

lemma weightLoss_pos : 0 < weightLoss s := by
  have t := positive_high s
  unfold weightLoss
  positivity

lemma radius_charge {p d n : ℕ} (e : d = p ∨ d = p + 2) (h : n ≤ d) :
    Real.exp (8*n) * (((scaleHigh s)^d)⁻¹ * highRadius s ^ p) ≤ weightLoss s := by
  have k := positive_high s
  have t : Real.exp (8*n) ≤ Real.exp 16 * Real.exp 8 ^ p := by
    rw [← Real.exp_nat_mul,← Real.exp_add,Real.exp_le_exp]
    have q : (n:ℝ) ≤ p + 2 := by exact_mod_cast (by omega : n ≤ p + 2)
    linarith
  refine (mul_le_mul_of_nonneg_right t
    (mul_nonneg (by positivity) (pow_nonneg (highRadius_pos s).le _))).trans ?_
  rw [weightLoss,highRadius,div_pow]
  rcases e with rfl|rfl
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left _ _) (Real.exp_pos _).le)
    apply le_of_eq
    field_simp
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (Real.exp_pos _).le)
    apply le_of_eq
    rw [pow_add]
    field_simp

def coefficient (s : Scale l m H) (G : RootIndex l M → HighSeries l M) (a : Label l M) :=
  ((scaleHigh s)^deg a.val.2)⁻¹ • entry a.val.2 (G a.val.1)

def chargeAt (s : Scale l m H) (G : RootIndex l M → HighSeries l M) (a : Label l M) :=
  Real.exp (8 * (supportAt a.val.2).card) *
    (‖coefficient s G a‖ * highRadius s ^ powerAt a)

theorem charge_bound (G : RootIndex l M → HighSeries l M) (a : Label l M) :
    chargeAt s G a ≤ weightLoss s * ‖entry a.val.2 (G a.val.1)‖ := by
  have t := positive_high s
  rw [chargeAt,coefficient,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),
    mul_right_comm _ ‖_‖,← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (radius_charge s (relations a).2 (support_size _)) (norm_nonneg _)


end
end YMCS.Torus.Vacuum.Slice
