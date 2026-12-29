import DirectWard

/-!
# Absorbing losses from the chart and the link contraction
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
variable {r : Coefficients (subGrid l N i)}

open YMCS.ClassicalLift
variable {Z : Series (AngleSlot N)}


structure Allow (p : Setup l τ k) (q H G : ℝ) : Prop where
  qpos : 0 ≤ q
  large : 1 ≤ G
  paid : 0 ≤ H
  link : fee p q * l.val ≤ G
  gain : 2*G^5 ≤ Real.sqrt l.val

lemma root_large (l : ℕ+) : 1 ≤ Real.sqrt (l.val:ℝ) :=
  Real.one_le_sqrt.mpr (by exact_mod_cast l.pos)

lemma root_small (l : ℕ+) : Real.sqrt (l.val:ℝ) ≤ l.val := by
  exact (le_self_pow₀ (root_large l) (by decide : 2 ≠ 0)).trans
    (Real.sq_sqrt (by positivity)).le

lemma Allow.strict (a : Allow p q H G) : fee p q < 1 := by
  have h := le_self_pow₀ a.large (by decide : 5 ≠ 0)
  have e := (mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 2)).trans
    (a.gain.trans (root_small l))
  have t := a.link
  by_contra! w
  linarith only [t,e,a.large,le_mul_of_one_le_left (by positivity : 0 ≤ (l.val:ℝ)) w]

lemma Allow.small (a : Allow p q H G) (i : ℕ) :
    (G^i)^5 * stepSize l i ≤ (1/2:ℝ)^i := by
  have z := zero_lt_one.trans_le a.large
  rw [stepSize,← pow_mul,mul_comm i 5,pow_mul,← mul_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by norm_num),one_mul,mul_comm]
  exact a.gain

lemma Allow.step (a : Allow p q H G) (i : ℕ) : stepSize l i ≤ (1/2:ℝ)^i :=
  (le_mul_of_one_le_left (step_pos ..).le (one_le_pow₀ (one_le_pow₀ a.large))).trans (a.small i)

lemma Allow.open_gain (a : Allow p q H G) (i : ℕ) :
    (l.val:ℝ)^i * (G^i * ((l.val:ℝ)^i)⁻¹)^2 ≤ (1/2:ℝ)^i := by
  have z := one_le_pow₀ (n:=i) a.large
  calc
    _ = (G^i)^2 * stepSize l i ^ 2 := by rw [step_sq];field_simp
    _ ≤ (G^i)^5 * stepSize l i :=
      mul_le_mul (pow_le_pow_right₀ z (by decide))
        (by rw [sq];exact mul_le_of_le_one_right (step_pos ..).le (step_le ..))
        (sq_nonneg _) (pow_nonneg (zero_le_one.trans z) _)
    _ ≤ _ := a.small i

lemma Allow.closed_gain (a : Allow p q H G) (i : ℕ) (s : Sensor M) :
    s.factor l ^ i * (G^i)^5 / ((l.val:ℝ)^i)^3 ≤ (1/2:ℝ)^i := by
  have z := zero_lt_one.trans_le a.large
  calc
    _ ≤ ((Real.sqrt l.val)^5)^i * (G^i)^5 / ((l.val:ℝ)^i)^3 := by
      gcongr
      · exact (s.positive _).le
      exact s.maximal l
    _ = (G^i)^5 * stepSize l i := by
      rw [step_formula]
      conv_lhs => rhs;rw [← Real.sq_sqrt (show 0 ≤ (l.val:ℝ) by positivity)]
      have t : 0 < Real.sqrt l.val := by positivity
      field_simp
      ring
    _ ≤ _ := a.small i

#print axioms root_large
#print axioms root_small
#print axioms Allow.strict
#print axioms Allow.small
#print axioms Allow.step
#print axioms Allow.open_gain
#print axioms Allow.closed_gain

end YMCS.Marked.XJ.Match.Compatible.LocalLift
