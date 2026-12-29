import LevelGroupAddress
/-!
# Analytic input from arbitrary summable coefficients scaled to five times the ball radius
-/
set_option autoImplicit false
noncomputable section
open Finset Filter MeasureTheory
open scoped Classical Topology
namespace YMCS.Level.PureGuard
namespace Group
open Source Station YMCS.Torus YMCS.Torus.Vacuum
open scoped ENNReal
variable {ι α : Type} [Fintype ι] {r C ε : ℝ}
variable (T : Words ι α) (c : α → ℂ)
def normAt (d : Addr ι) := ∑' a : At T d, ‖c a.val‖

def scale (r : ℝ) (Y : Vec ι) := (5*r)⁻¹ • Y

lemma scale_lt (hr : 0 < r) {Y : Vec ι} (h : ‖Y‖ < 5*r) : ‖scale r Y‖ < 1 := by
  rw [scale,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),← div_eq_inv_mul]
  exact (div_lt_one (by positivity)).mpr h

def collect (hr : 0 < r) (q : Summable (fun a => ‖c a‖)) : Input ι (Addr ι) r where
  S d := d.val
  some d := d.property
  B d := normAt T c d / r^2
  f d Y := read (slice T d) (coeff T c d) (scale r Y)
  ctrl d := by
    have t : Summable (fun a => ‖coeff T c d a‖) := q.subtype (· ∈ At T d)
    refine ⟨hr,div_nonneg (tsum_nonneg (fun _ => norm_nonneg _)) (sq_nonneg _),?_,?_⟩
    · intro Y h
      have a : AnalyticAt ℂ (scale r) Y := ((5*r)⁻¹ • ContinuousLinearMap.id ℂ (Vec ι)).analyticAt _
      exact (regular (slice T d) (coeff T c d) t (scale_lt hr h)).comp (f:=scale r) a
    intro Y h
    rw [div_mul_cancel₀ _ (pow_ne_zero _ hr.ne')]
    exact tsum_of_norm_bounded t.hasSum (bound _ _ (scale_lt hr h).le)
  dep d X Y e := depends _ _ _ _ _ fun i hi =>
    congrArg ((5*r)⁻¹ • ·) (e i hi)

#print axioms collect

end Group

end YMCS.Level.PureGuard
