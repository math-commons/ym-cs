import SlopeSign
/-!
# Enlarge the three sines of the Wilson symbol by t
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

def sq (v : Triple) := (v 0)^2 + (v 1)^2 + (v 2)^2
def B (q : Triple) := sq (sine q)
def J (q : Triple) := jac (even q) (sine q) (cosine q)
def M (t : ℝ) (q : Triple) := (even q)^2 + t^2 * B q
def density (t : ℝ) (q : Triple) := t^3 * J q / M t q ^ 2
def rate (t : ℝ) (q : Triple) :=
  t^2 * (3*(even q)^2 - t^2 * B q) * J q / M t q ^ 3

lemma sq_nn (v : Triple) : 0 ≤ sq v := by unfold sq; positivity
lemma unit (q : Triple) : M 1 q = mag (even q) (sine q) := by unfold M B sq mag; ring
lemma lower (q : Triple) (ht : 1 ≤ t) : 1 ≤ M t q := by
  have a : 1 ≤ t^2 := by nlinarith
  have b : 0 ≤ B q := sq_nn _
  calc
    _ ≤ M 1 q := by rw [unit]; exact gap q
    _ ≤ M t q := by unfold M; rw [one_pow,one_mul]; gcongr; exact le_mul_of_one_le_left b a

lemma positive (q : Triple) (ht : 0 < t) : 0 < M t q := by
  rcases lt_or_ge t 1 with h|h
  · have l : 0 < t^2 * M 1 q := mul_pos (by positivity) (by rw [unit]; exact zero_lt_one.trans_le (gap q))
    refine l.trans_le ?_
    unfold M
    rw [one_pow,one_mul,mul_add]
    exact add_le_add_left (mul_le_of_le_one_left (sq_nonneg _) (by nlinarith)) _
  exact zero_lt_one.trans_le (lower q h)

lemma density_unit : density 1 = radial := by
  funext q
  rw [density,unit,one_pow,one_mul]
  rfl

lemma density_deriv (q : Triple) (ht : 0 < t) :
    HasDerivAt (fun u => density u q) (rate t q) t := by
  have e : HasDerivAt (fun u => M u q) (2*t*B q) t := by
    simpa [M] using ((((hasDerivAt_id' t).pow 2).mul_const (B q)).const_add ((even q)^2))
  have r := (((hasDerivAt_id' t).pow 3).mul_const (J q)).div (e.pow 2)
    (pow_ne_zero 2 (positive q ht).ne')
  unfold density rate
  convert r using 1 <;> try rfl
  simp only [Pi.pow_apply]
  have h := (positive q ht).ne'
  push_cast
  field_simp
  unfold M
  ring

lemma density_cont (ht : 0 < t) : Continuous (density t) := by
  unfold density
  exact Continuous.div (by unfold J jac even sine cosine; fun_prop)
    (by unfold M even B sq sine; fun_prop) (fun q => (pow_pos (positive q ht) _).ne')

#print axioms density_deriv

end YMCS.Terminal.Band.Scale
end
