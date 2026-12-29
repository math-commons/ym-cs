import DirectCeiling

/-!
# A curvature estimate allowing a growing bound on the normalized link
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


lemma price_growth (r : ℝ) (h : 1 ≤ G) :
    Ward.Path.price r G ≤ Ward.Path.price r 1 * G^4 := by
  have g : 0 ≤ G := zero_le_one.trans h
  have z : Ward.Path.constant r G ≤ Ward.Path.constant r 1 * G := by
    unfold Ward.Path.constant
    rw [max_mul_of_nonneg _ _ g,max_mul_of_nonneg _ _ g,one_mul]
    rw [mul_one,mul_right_comm _ G (Real.exp _)]
    exact max_le_max h le_rfl
  unfold Ward.Path.price
  rw [max_mul_of_nonneg _ _ (by positivity)]
  apply max_le_max
  · rw [mul_assoc,← mul_pow]
    have t : 0 ≤ Ward.Path.constant r G := zero_le_one.trans (le_max_left ..)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ t z _) (by norm_num)
  exact le_mul_of_one_le_right (by norm_num) (one_le_pow₀ h)

def wardFee (p : Setup l τ k) := max 1 (Ward.Path.price p.s₂.r 1 * (1+localFee p))

theorem intermediate_ward {R : Stage (AngleSlot N)} {W : Weight (AngleSlot N →₀ ℕ)}
    (c : 1 ≤ C) (k : 0 ≤ K) (h : 1 ≤ G)
    (a : potential R p.s₂.disk.data.pos G)
    (u : ordinary R p.s₂.disk.data.pos (C+localFee p * G^2))
    (z : Defect R p.s₂.disk.data.pos (p.t/2) (K / R.b^2) 1 W Z) :
    cost W Z ≤ K * wardFee p * G^5 * C / R.b^3 := by
  have t := fee_nonneg p
  have y := zero_lt_one.trans_le c
  have d := zero_lt_one.trans_le h
  have b := zero_lt_one.trans_le R.big
  have e : C+localFee p * G^2 ≤ G*((1+localFee p)*G*C) := by
    rw [show G*((1+localFee p)*G*C) = C*G^2 + localFee p*G^2*C by ring]
    exact add_le_add (le_mul_of_one_le_right y.le (one_le_pow₀ h))
      (le_mul_of_one_le_right (by positivity) c)
  have g : ordinary R p.s₂.disk.data.pos (G*((1+localFee p)*G*C)) := by
    intro m x i j
    exact (u m x i j).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right e (by positivity)) (by positivity))
  have f := linear_defect z d.le
    (one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (le_add_of_nonneg_right t) h) c) (half_pos p.pos).ne' a g
  have q := price_nonneg p.s₂.r 1
  calc
    _ ≤ K / R.b^2 * (Ward.Path.price p.s₂.r 1 * G^4) * R.b⁻¹ * ((1+localFee p)*G*C) := by
      refine f.trans ?_
      gcongr
      exact price_growth _ h
    _ = K * (Ward.Path.price p.s₂.r 1 * (1+localFee p)) * G^5 * C / R.b^3 := by
      field_simp
    _ ≤ _ := by
      gcongr
      exact le_max_right ..

#print axioms price_growth
#print axioms intermediate_ward

end YMCS.Marked.XJ.Match.Compatible.LocalLift
