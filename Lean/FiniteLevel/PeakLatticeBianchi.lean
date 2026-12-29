import PeakLatticeSup
/-!
# The normalized Bianchi residual is at most six lattice spacings
-/
set_option autoImplicit false
noncomputable section
open Finset Matrix
open scoped Classical RealInnerProductSpace Matrix.Norms.L2Operator
namespace YMCS.Peak.Lattice
open YMCS.Torus YMCS.Torus.Vacuum
open YMCS.Torus.Vacuum.Colour YMCS.Peak.Shift
variable {M : Shape} {h c b r : ℝ} {U : Field M} {x y : Site M} {i j : Axis} {g : SU}
variable {v : Sections M}
variable {V : Axis → Sections M} {δ m : ℝ}
def dual (U : Field M) (h : ℝ) (i : Axis) : Uniform M :=
  fun x => (h⁻¹)^2 • sine (Torus.face U x (i+1) (i+2))

lemma dual_diff (U : Field M) (x : Site M) (i : Axis) (h : ℝ) :
    diff h (direct U i) (dual U h i) x = (h⁻¹)^3 • flux U x i (i+1) (i+2) := by
  change h⁻¹ • (direct U i (dual U h i) x - dual U h i x) = _
  rw [direct_at,dual,dual,map_smul,← smul_sub,smul_smul,flux]
  rw [show h⁻¹*(h⁻¹)^2 = (h⁻¹)^3 by ring]

theorem Cap.dual_le (f : Cap U h) (hh : 0 < h) (i : Axis) :
    ‖dual U h i‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun x => ?_
  rw [dual,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),
    ← lie_isometry,← project_sine]
  exact (mul_le_mul_of_nonneg_left ((project_le _).trans (f x _ _)) (sq_nonneg _)).trans_eq
    (by field_simp)

theorem Cap.bianchi_le (f : Cap U h) (hh : 0 < h) :
    ‖bianchi h (direct U) (dual U h)‖ ≤ 6*h := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun x => ?_
  rw [bianchi,Fin.sum_univ_three,Pi.add_apply,Pi.add_apply,dual_diff,dual_diff,dual_diff,
    ← smul_add,← smul_add,norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity : 0 < (h⁻¹)^3)]
  exact (mul_le_mul_of_nonneg_left (f.cube_bound x 0 1 2)
    (by positivity : 0 ≤ (h⁻¹)^3)).trans_eq (by field_simp)

#print axioms dual_diff
#print axioms Cap.dual_le
#print axioms Cap.bianchi_le

end YMCS.Peak.Lattice
