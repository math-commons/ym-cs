import PeakFrameLocal
/-!
# The angular chart in real three-vector notation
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
variable {χ : Site M → ℝ} {Y₀ : Field M}
variable {g₀ g₁ f₀ f₁ : SU}
variable {T : Finset (Site M)}
open Filter
open scoped Topology

variable {γ : Frames M} {e : Site M × Axis} {P₀ : List (Axis × Bool)}
variable {v₀ w₀ : Lattice.Uniform M}
open YMCS.Ward.Path
variable {c₀ : ℝ}
def angleVec (g : SU) := (1-defect g)⁻¹ • sine g

lemma cos_part (g : SU) : 1-defect g = (g.val 0 0).re := by
  rw [defect,Matrix.trace_fin_two,(quaternion g).1,Complex.add_re,Complex.conj_re]
  ring

lemma angleVec_at (U : Field M) (i : Axis) (x : Site M) :
    colors (Vacuum.coord U) i x = angleVec (U (x,i)) := by
  ext c
  simp [colors,Vacuum.coord,angleVec,cos_part,sine,Colour.unpack,Vacuum.color,
    Matrix.smul_apply,Complex.real_smul]

lemma sine_size (g : SU) : ‖sine g‖ ≤ op.d g 1 := by
  rw [← lie_isometry,← project_sine]
  exact project_le _

lemma defect_le (p : op.d g 1 ≤ a) : defect g ≤ a^2/2 := by
  linarith only [defect_distance g,pow_le_pow_left₀ (show 0 ≤ op.d g 1 from norm_nonneg _) p 2]

lemma cos_lower (h : op.d g 1 ≤ 1) : 1/2 ≤ 1-defect g := by
  linarith only [defect_le h]

theorem angle_size (h : op.d g 1 ≤ 1) : ‖angleVec g‖ ≤ 2*op.d g 1 := by
  have y := cos_lower h
  rw [angleVec,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr (by linarith))]
  refine mul_le_mul ?_ (sine_size g) (norm_nonneg _) (by norm_num)
  rw [inv_le_iff_one_le_mul₀ (by linarith)]
  linarith

#print axioms angleVec_at
#print axioms angle_size

end YMCS.Peak.Lattice
