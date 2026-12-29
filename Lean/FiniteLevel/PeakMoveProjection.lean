import PeakMoveChart
/-!
# Skew projection removes the quadratic normalization error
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

lemma project_one : project 1 = 0 := by
  change (1/2:ℝ) • ((1:Block)-star 1) = 0
  rw [star_one,sub_self,smul_zero]

lemma project_lie (u : Colour.Triple) : project (Colour.lie u) = Colour.lie u := by
  change (1/2:ℝ) • (Colour.lie u-(Colour.lie u)ᴴ) = _
  rw [Colour.skew]
  module

lemma arc_project (u : Colour.Triple) (a : ℝ) :
    project ((arc u a).val-1) = scale u a • (a • Colour.lie u) := by
  rw [arc_value,map_sub,map_smul,map_add,map_smul,project_one,project_lie,zero_add,sub_zero]

lemma scale_close (hu : ‖u‖ ≤ 1) (ha : |a| ≤ h) : |scale u a - 1| ≤ h^2 := by
  have z := pow_le_pow_left₀ (abs_nonneg a) ha 2
  rw [sq_abs] at z
  have p := pow_le_pow_left₀ (norm_nonneg _) hu 2
  exact (scale_bounds u a).2.2.trans
    ((mul_le_of_le_one_right (sq_nonneg a) (by simpa using p)).trans z)

lemma tangent_le (hu : ‖u‖ ≤ 1) (ha : |a| ≤ h) : ‖a • Colour.lie u‖ ≤ h := by
  rw [norm_smul,Real.norm_eq_abs,lie_isometry]
  exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans ha

theorem arc_skew (hu : ‖u‖ ≤ 1) (ha : |a| ≤ h) :
    ‖project ((arc u a).val-1) - a • Colour.lie u‖ ≤ h^3 := by
  have e (Y : Block) : scale u a • Y - Y = (scale u a - 1) • Y := by module
  rw [arc_project,e,norm_smul,Real.norm_eq_abs]
  exact (mul_le_mul (scale_close hu ha) (tangent_le hu ha) (norm_nonneg _)
    (sq_nonneg _)).trans_eq (by ring)

#print axioms arc_project
#print axioms arc_skew

end YMCS.Peak.Lattice
