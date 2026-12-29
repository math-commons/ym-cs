import PeakClearSurface
/-!
# Exact endpoints and a second order approximation to fractional links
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
variable {P : (Axis → Uniform M) →ₗ[ℝ] (Axis → Uniform M)} {paths : Axis → List (Tap Axis)}
variable {D E H B₀ : Axis → Uniform M} {δ : ℝ}
variable {J d : ℝ} {W : Field M} {A₀ : Field M → ℝ}

def part (r a : ℝ) (g : SU) : SU :=
  if a = 0 then 1 else if a = 1 then g else arc (r⁻¹ • sine g) (a*r)

lemma part_zero (r : ℝ) (g : SU) : part r 0 g = 1 := if_pos rfl
lemma part_one (r : ℝ) (g : SU) : part r 1 g = g := by simp [part]

lemma part_error (p : op.d g 1 ≤ r) (hr : 0 < r) (sm : r ≤ 1) (ha : |a| ≤ 1) :
    ‖(part r a g).val - 1 - a • (g.val - 1)‖ ≤ 3*r^2 := by
  have u : ‖r⁻¹ • sine g‖ ≤ 1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < r⁻¹),
      inv_mul_le_iff₀ hr,mul_one,← lie_isometry,← project_sine]
    exact (project_le _).trans p
  have d : |a*r| ≤ r := by
    rw [abs_mul,abs_of_pos hr]
    exact mul_le_of_le_one_left hr.le ha
  have e := inc_error u d sm
  rw [inc,Colour.times,smul_smul,mul_assoc,mul_inv_cancel₀ hr.ne',mul_one,← project_sine] at e
  have z : ‖g.val - 1 - project (g.val - 1)‖ ≤ r^2 := by
    rw [lost_scalar,norm_smul,Real.norm_eq_abs,abs_neg,
      abs_of_pos (by norm_num : (0:ℝ) < 1/2),CStarRing.norm_star_mul_self,← sq]
    exact (mul_le_of_le_one_left (sq_nonneg _) (by norm_num : (1/2:ℝ) ≤ 1)).trans
      (pow_le_pow_left₀ (norm_nonneg _) p _)
  by_cases a₀ : a = 0
  · rw [a₀,part_zero,zero_smul,sub_zero,show (1:SU).val = 1 from rfl,sub_self,norm_zero]
    positivity
  by_cases a₁ : a = 1
  · rw [a₁,part_one,one_smul,sub_self,norm_zero]
    positivity
  rw [part,if_neg a₀,if_neg a₁]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (a • project (g.val - 1)) _).trans ?_
  rw [← smul_sub,norm_smul,Real.norm_eq_abs,norm_sub_rev (project _)]
  linarith only [e,(mul_le_of_le_one_left (norm_nonneg _) ha).trans z]

#print axioms part_error

end YMCS.Peak.Lattice
