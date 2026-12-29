import PeakLatticeInner
/-!
# The actual scaled commutator agrees with the sine bracket up to second order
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
def act (U : Field M) (h : ℝ) (i j : Axis) (v : Sections M) : Sections M :=
  WithLp.toLp 2 (fun x => (h⁻¹)^2 • lieBracket (sine (Torus.face U x i j)) (v x))

lemma Cap.bracket (f : Cap U h) (hh : 0 < h) (i j : Axis) (v : Sections M) :
    ‖Shift.face h (transport U i) (transport U j) v - act U h i j v‖ ≤
      2*h^2*‖v‖ := by
  refine sections_le (by positivity) ?_
  intro x
  change ‖Shift.face h (transport U i) (transport U j) v x -
    (h⁻¹)^2 • lieBracket (sine (Torus.face U x i j)) (v x)‖ ≤ _
  rw [face_at,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (color_error _ _) (sq_nonneg _)).trans ?_
  have hm := pow_le_pow_left₀ (show 0 ≤ op.d (Torus.face U x i j) 1 from norm_nonneg _)
    (f x i j) 2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hm (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _))
    (sq_nonneg _)).trans_eq ?_
  field_simp

lemma act_inner (U : Field M) (h : ℝ) (i j : Axis) (u v : Sections M) :
    -⟪u,act U h i j v⟫ = ∑ x, (h⁻¹)^2 *
      ⟪sine (Torus.face U x i j),lieBracket (u x) (v x)⟫ := by
  rw [PiLp.inner_apply,← sum_neg_distrib]
  refine sum_congr rfl fun x _ => ?_
  change -⟪u x,(h⁻¹)^2 • lieBracket (sine (Torus.face U x i j)) (v x)⟫ = _
  rw [real_inner_smul_right,← mul_neg,skew_sign]

#print axioms Cap.bracket
#print axioms act_inner

end YMCS.Peak.Lattice
