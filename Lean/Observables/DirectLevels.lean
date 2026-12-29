import DirectReading

/-!
# The scaling factor attached to each of the three types of measurement
-/
set_option autoImplicit false
noncomputable section
open Filter Finset
open scoped Topology ComplexConjugate Classical NNReal YMCS.AbsoluteSeries
namespace YMCS.Marked.XJ.Match.Compatible.LocalLift
open YMCS.Torus YMCS.Torus.Cells YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Slice YMCS.Torus.Vacuum.Slice.Continuation
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.AbsoluteComposition YMCS.SpatialCost YMCS.Evaluation
open YMCS.MeanSeries YMCS.Ward.Path YMCS.Ward.Curvature
open YMCS.AbsoluteSeries YMCS.RowSubstitution
variable {k : ℤ} {l : ℕ+} {τ : ℝ} {p : Setup l τ k}
variable {M N P : Shape} {i j d n : ℕ} {C D K q H G : ℝ}
variable {X : Atlas l N} {V : Views l N} {B : Moves l N}
variable {x : Site M} {f g : Field N → ℂ}
variable {s : Sensor M} {y : Site (subGrid l N i)} {u : Sensor (subGrid l N i)}
variable {z : Site (subGrid l N (i+1))} {o : Sensor (subGrid l N (i+1))}


def Sensor.factor (l : ℕ+) : Sensor M → ℝ
  | .link .. => l.val
  | .face .. => (l.val:ℝ)^2
  | .delta .. => (Real.sqrt l.val)^5

lemma Sensor.positive (s : Sensor M) (l : ℕ+) : 0 < s.factor l := by
  cases s <;> simp only [factor] <;> positivity

lemma Sensor.minimal (l : ℕ+) (s : Sensor M) : (l.val:ℝ) ≤ s.factor l := by
  have e : 1 ≤ Real.sqrt (l.val:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast l.pos)
  have r : (l.val:ℝ) = Real.sqrt (l.val:ℝ)^2 := (Real.sq_sqrt (by positivity)).symm
  cases s <;> simp only [factor]
  · exact le_rfl
  · exact le_self_pow₀ (by exact_mod_cast l.pos) (by decide)
  exact r.le.trans (pow_le_pow_right₀ e (by decide))

lemma Sensor.maximal (l : ℕ+) (s : Sensor M) : s.factor l ≤ (Real.sqrt l.val)^5 := by
  have e : 1 ≤ Real.sqrt (l.val:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast l.pos)
  have r : (l.val:ℝ) = Real.sqrt (l.val:ℝ)^2 := (Real.sq_sqrt (by positivity)).symm
  cases s <;> simp only [factor]
  · exact r.le.trans (pow_le_pow_right₀ e (by decide))
  · conv_lhs => rw [r,← pow_mul]
    exact pow_le_pow_right₀ e (by decide)
  exact le_rfl

lemma Sensor.exact_power (l : ℕ+) (i : ℕ) (s : Sensor M) (h : ¬s.closed) :
    s.factor l ^ i = (l.val:ℝ)^i := by
  cases s <;> simp [closed,factor] at *

lemma rate_full (p : Setup l τ k) (i : ℕ) {a : ℝ} (z : 0 ≤ a) :
    rateMove p i a ≤ Real.exp (p.s₂.r*a) :=
  Real.exp_le_exp.mpr (mul_le_of_le_one_right
    (mul_nonneg p.s₂.disk.data.pos.le z) (Ward.Path.ratio_one _))

lemma rate_split (p : Setup l τ k) (i : ℕ) (a : ℝ) :
    rateMove p i a ≤ 1 + stepSize l i * Real.exp (p.s₂.r*a) := by
  have u : unitScale l i ≤ 1 := Ward.Path.ratio_one _
  have g := units_nonneg l i
  have r := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (p.s₂.r*a))
    (sub_nonneg.mpr u) g (sub_add_cancel _ _)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,mul_one] at r
  have t : unitScale l i ≤ stepSize l i := by
    have y := step_le l i
    have h := step_pos l i
    have e : stepSize l i ^ 2 = unitScale l i := by
      rw [step_sq];simp [unitScale,Ward.Path.ratio,dilation]
    rw [← e,sq]
    exact mul_le_of_le_one_right h.le y
  unfold rateMove
  rw [mul_comm]
  exact r.trans (add_le_add (sub_le_self _ g)
    (mul_le_mul_of_nonneg_right t (Real.exp_pos _).le))

lemma step_formula (l : ℕ+) (i : ℕ) : stepSize l i = ((Real.sqrt l.val)^i)⁻¹ := by
  rw [stepSize,inv_pow]

#print axioms Sensor.positive
#print axioms Sensor.minimal
#print axioms Sensor.maximal
#print axioms Sensor.exact_power
#print axioms rate_full
#print axioms rate_split
#print axioms step_formula

end YMCS.Marked.XJ.Match.Compatible.LocalLift
