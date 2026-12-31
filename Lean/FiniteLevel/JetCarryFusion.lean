import JetCarryWeight
/-!
# Summing newly formed pairs through fusion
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


/-- The relative price of a fresh pair is proportional to x³.
Use two powers against the spare exponential and one against
the difference between the two consecutive exponential weights. -/
theorem fusion_gap {x y : ℝ} (hc : 0 < c) (hx : 0 ≤ x) (hy : 2*x ≤ y) :
    x^3*exp (-(3*c*x)) ≤ (YMCS.Curvature.Scales.price c 2 / c) * (exp (-(c*x)) - exp (-(c*y))) := by
  have q := (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hy hc.le)))
  have u : c*x*exp (-(c*(2*x))) ≤ exp (-(c*x)) - exp (-(c*y)) := by
    have v := mul_le_mul_of_nonneg_right (add_one_le_exp (c*x)) (exp_pos (-(c*(2*x)))).le
    rw [← exp_add,show c*x + -(c*(2*x)) = -(c*x) by ring] at v
    linarith
  have a := mul_le_mul_of_nonneg_right (monomial hc hx 2)
    (show 0 ≤ c*x*exp (-(c*(2*x))) by positivity)
  calc
    _ = x^2*exp (-(c*x)) * (c*x*exp (-(c*(2*x)))) / c := by
      rw [show -(3*c*x) = -(c*x) + -(c*(2*x)) by ring,exp_add]
      field_simp
    _ ≤ YMCS.Curvature.Scales.price c 2 * (exp (-(c*x)) - exp (-(c*y))) / c :=
      div_le_div_of_nonneg_right (a.trans (mul_le_mul_of_nonneg_left u (by unfold YMCS.Curvature.Scales.price; positivity))) hc.le
    _ = _ := by ring

namespace Rule
variable (r : Rule p) {z : ℝ}
def pairFactor := r.K^2 * 4 * correctionPrice p
def H := (r.B * r.pairFactor) * (YMCS.Curvature.Scales.price r.c 2 / r.c)
def bond (z β : ℝ) := r.H * units z β * r.mult β * exp (-(r.c*(z*β)))
def budget := 2*exp 8 * (r.H*(l.val:ℝ)^4*2)

lemma pair_pos : 0 < r.pairFactor := by
  have := r.K_pos
  have := correction_pos p
  unfold pairFactor
  positivity

lemma H_pos : 0 < r.H := by
  have := r.pair_pos
  have := r.pos
  have := r.decay
  unfold H YMCS.Curvature.Scales.price
  positivity

lemma budget_pos : 0 < r.budget := by
  have := r.H_pos
  unfold budget
  positivity

lemma bond_pos (hz : 0 < z) (h : r.threshold ≤ β) : 0 < r.bond z β :=
  mul_pos (mul_pos (mul_pos r.H_pos (units_pos hz
    (r.floor.trans_le (r.threshold_floor.trans h)))) (zero_lt_one.trans_le
    (r.mult_bounds h).1)) (exp_pos _)

lemma scales (hz : 0 < z) (h : r.threshold ≤ β/l.val) :
    2*(z*(β/l.val)) ≤ z*β := by
  have t := r.floor.trans_le (r.threshold_floor.trans h)
  have v : (2:ℝ) ≤ l.val := by exact_mod_cast r.block
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ hz.le
  exact (mul_le_mul_of_nonneg_right v t.le).trans_eq (mul_div_cancel₀ _ (by positivity))

lemma bond_size (hz : 0 < z) (h : r.threshold ≤ β/l.val) :
    weight (r.bond z β) ≤ r.budget * units z (β/l.val) * exp (-(2*r.c*(z*(β/l.val)))) := by
  have t := units_pos hz (r.floor.trans_le (r.threshold_floor.trans h))
  have k : 2*r.c*(z*(β/l.val)) ≤ r.c*(z*β) := by
    rw [mul_comm 2,mul_assoc]
    exact mul_le_mul_of_nonneg_left (r.scales hz h) r.decay.le
  have := r.H_pos
  rw [bond,weight,units_scale l z β]
  calc
    _ ≤ 2*exp 8 * (r.H * ((l.val:ℝ)^4*units z (β/l.val)) * 2 *
        exp (-(2*r.c*(z*(β/l.val))))) := by
      have := (r.mult_bounds (r.previous h)).2
      gcongr
    _ = _ := by unfold budget; ring

#print axioms fusion_gap
#print axioms bond_size
end Rule
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
