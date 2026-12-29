import PeakHodgeMatched
import ProjectiveLink
/-!
# A normalized real link variation in the existing compact chart
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
open YMCS.Torus.Prediction
variable {M : Shape} {U : Field M} {o x y : Site M} {i j : Axis} {g f : SU}
variable {h t s r a b c l K G L R m q : ℝ} {n N : ℕ}
variable {u v w z : Colour.Triple} {X Y A B : Block}
variable {F : Axis → Uniform M} {V : Axis → Sections M}

def arc (u : Colour.Triple) (a : ℝ) := curve u a
def scale (u : Colour.Triple) (a : ℝ) := YMCS.Ward.Link.weight u a

lemma arc_value (u : Colour.Triple) (a : ℝ) :
    (arc u a).val = scale u a • ((1:Block) + a • Colour.lie u) := by
  rw [arc,YMCS.Ward.Link.normalized,scale,Vacuum.line]
  ext i j
  simp [Colour.lie,Complex.real_smul,mul_add]

lemma curve_size (u : Colour.Triple) (a : ℝ) :
    Prediction.size (Vacuum.line u a) = √(1+a^2*‖u‖^2) := by
  rw [Prediction.size,quaternion_det (quaternion_line ..),Complex.ofReal_re,
    PiLp.norm_sq_eq_of_L2,Fin.sum_univ_three]
  congr 1
  simp [Vacuum.line,algebra,Complex.normSq_apply,one_apply]
  ring

theorem scale_bounds (u : Colour.Triple) (a : ℝ) :
    0 ≤ scale u a ∧ scale u a ≤ 1 ∧ |scale u a - 1| ≤ a^2*‖u‖^2 := by
  let d := Prediction.size (Vacuum.line u a)
  have e : 1 ≤ d := YMCS.Ward.Link.size u a
  have p := zero_lt_one.trans_le e
  have q₀ : d^2 = 1+a^2*‖u‖^2 := by
    unfold d
    rw [curve_size,Real.sq_sqrt (by positivity)]
  change 0 ≤ d⁻¹ ∧ d⁻¹ ≤ 1 ∧ |d⁻¹-1| ≤ _
  have s₀ := inv_le_one_of_one_le₀ e
  refine ⟨by positivity,s₀,?_⟩
  rw [abs_of_nonpos (sub_nonpos.mpr s₀)]
  have b₀ : 1-d⁻¹ ≤ d-1 := by
    have z := sq_nonneg (d-1)
    apply le_of_mul_le_mul_right _ p
    rw [sub_mul,inv_mul_cancel₀ p.ne']
    linarith
  nlinarith only [b₀,e,q₀]

#print axioms arc_value
#print axioms curve_size
#print axioms scale_bounds

end YMCS.Peak.Lattice
