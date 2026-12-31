import EightCorners
import RadialProfile
/-!
# Continuous coefficients in a folded chart and the signed corner count
-/
set_option autoImplicit false
noncomputable section
open MeasureTheory Real Finset Filter
open scoped Topology
namespace YMCS.Terminal.Band.Scale
variable {t : ℝ}

def flip (b : Bool) : ℝ := if b then -1 else 1

lemma cos_fold (b : Bool) (x : ℝ) : cos (fold b x) = flip b * cos x := by
  cases b
  · simp [fold,flip]
  rw [fold]
  split <;> simp [flip,cos_add]

lemma sin_fold (b : Bool) (x : ℝ) : sin (fold b x)^2 = sin x^2 := by
  cases b
  · rfl
  rw [fold]
  split <;> simp [sin_add]

def A (b : Corner) (q : Triple) := even (chart b q)
def jacobian (b : Corner) (q : Triple) := J (chart b q)

lemma A_cont (b : Corner) : Continuous (A b) := by
  change Continuous (fun q => A b q)
  simp only [A,even,chart,cos_fold]
  fun_prop

lemma jac_cont (b : Corner) : Continuous (jacobian b) := by
  change Continuous (fun q => jacobian b q)
  simp only [jacobian,J,jac,even,sine,cosine,chart,cos_fold,sin_fold]
  fun_prop

lemma M_chart (t : ℝ) (b : Corner) (q : Triple) :
    M t (chart b q) = (A b q)^2 + t^2 * B q := by
  simp only [M,A,B,sq,sine,chart,sin_fold]

lemma A_large (b : Corner) : 1 ≤ |A b 0| := by
  simp only [A,even,chart,cos_fold,Pi.zero_apply,cos_zero,mul_one]
  cases b 0 <;> cases b 1 <;> cases b 2 <;> norm_num [flip]

def charge (b : Corner) := jacobian b 0 / |A b 0|
def choices : Corner ≃ Bool × Bool × Bool where
  toFun b := (b 0,b 1,b 2)
  invFun c := ![c.1,c.2.1,c.2.2]
  left_inv b := by funext i; fin_cases i <;> rfl
  right_inv c := rfl

theorem charge_sum : ∑ b : Corner, charge b = -2 := by
  rw [← Equiv.sum_comp choices.symm]
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,charge,jacobian,J,jac,A,even,cosine,sine,
    chart,cos_fold,sin_fold,Pi.zero_apply,cos_zero,sin_zero]
  have e (x y z : Bool) : ![x,y,z] (2:Fin 3) = z := rfl
  norm_num [choices,flip,e]

#print axioms charge_sum

end YMCS.Terminal.Band.Scale
end
