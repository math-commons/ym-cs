import PeakAngleNear
/-!
# Local expansion of a two-link side under arbitrary small partial changes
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
lemma angle_tail (p : op.d g 1 ≤ 1) :
    ‖angleVec g - sine g‖ ≤ (op.d g 1)^2 := by
  have e : angleVec g - sine g = defect g • angleVec g := by
    rw [← angle_real p]
    module
  have hp : 0 ≤ op.d g 1 := norm_nonneg _
  have h₀ : 0 ≤ defect g := by linarith only [defect_distance g,sq_nonneg (op.d g 1)]
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_nonneg h₀]
  refine (mul_le_mul (defect_le le_rfl) (angle_size p) (norm_nonneg _) (by positivity)).trans ?_
  linarith only [mul_le_mul_of_nonneg_left p (sq_nonneg (op.d g 1))]

structure LinkTest (g f : SU) (a : ℝ) : Prop where
  start : op.d g 1 ≤ 1
  stop : op.d f 1 ≤ 1
  size : op.d g 1 ≤ a
  move : op.d f g ≤ 2*a^2

lemma LinkTest.error (t : LinkTest g f a) : ‖sine g - angleVec f‖ ≤ 13*a^2 := by
  rw [norm_sub_rev]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (angleVec g) _).trans ?_
  linarith only [angle_lip t.start t.stop t.move,angle_tail t.start,
    pow_le_pow_left₀ (show 0 ≤ op.d g 1 from norm_nonneg _) t.size 2]

lemma LinkTest.pair (t : LinkTest g f a) (s : LinkTest g₀ f₀ a) :
    op.d (g*g₀) 1 ≤ 2*a ∧ ‖sine (g*g₀) - (angleVec f + angleVec f₀)‖ ≤ 27*a^2 := by
  constructor
  · simpa only [one_mul,← two_mul] using
      (Forest.mul_dist g g₀ 1 1).trans (add_le_add t.size s.size)
  have e := (sine_add g g₀).trans (mul_le_mul t.size s.size (norm_nonneg _)
    ((norm_nonneg _).trans t.size))
  refine (norm_sub_le_norm_sub_add_norm_sub _ (sine g+sine g₀) _).trans ?_
  rw [add_sub_add_comm (sine g)]
  linarith only [e,(norm_add_le _ _).trans (add_le_add t.error s.error)]

#print axioms angle_tail
#print axioms LinkTest.pair

end YMCS.Peak.Lattice
