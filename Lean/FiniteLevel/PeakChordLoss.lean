import PeakChordRadius
/-!
# The radius changes by at most a quadratic chord cost per parameter increment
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

theorem segment_square (g f : SU) (s t : ℝ) :
    |‖segmentQ g f t‖^2 - ‖segmentQ g f s‖^2| =
      |t-s| * |1-(t+s)| * (op.d f g)^2 := by
  have z : (‖segmentQ g f t‖^2 - ‖segmentQ g f s‖^2) • (1:Block) =
      (-((t-s)*(1-(t+s)))) • (star (f.val-g.val)*(f.val-g.val)) := by
    rw [sub_smul,← segment_polar,← segment_polar,segment_identity,segment_identity]
    module
  have e := congrArg norm z
  rw [norm_smul,norm_one,mul_one,Real.norm_eq_abs,norm_smul,Real.norm_eq_abs,
    abs_neg,abs_mul,CStarRing.norm_star_mul_self,← sq] at e
  exact e

lemma segment_lower (a : op.d f g ≤ 1/2) (ht : |t| ≤ 1) :
    1/2 ≤ ‖segmentQ g f t‖ := by
  have b := (abs_norm_sub_norm_le _ _).trans_eq (segment_dist g f 0 t)
  rw [show segmentQ g f 0 = g.val by simp [segmentQ],unit_norm,sub_zero] at b
  have d : |t| * op.d f g ≤ 1/2 := (mul_le_of_le_one_left (norm_nonneg _) ht).trans a
  linarith only [(abs_le.mp b).1,d]

theorem segment_loss (a : op.d f g ≤ 1/2)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    |‖segmentQ g f t‖ - ‖segmentQ g f s‖| ≤ |t-s| * (op.d f g)^2 := by
  have b : 1 ≤ ‖segmentQ g f t‖ + ‖segmentQ g f s‖ := by
    linarith only [segment_lower a ((abs_of_nonneg ht).le.trans ht₁),
      segment_lower a ((abs_of_nonneg hs).le.trans hs₁)]
  refine (le_mul_of_one_le_right (abs_nonneg _) b).trans ?_
  have d (x y : ℝ) : (x-y)*(x+y) = x^2-y^2 := by ring
  rw [← abs_of_nonneg (show 0 ≤ ‖segmentQ g f t‖ + ‖segmentQ g f s‖ by positivity),
    ← abs_mul,d,segment_square]
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (abs_nonneg _)
    (abs_le.mpr ⟨by linarith,by linarith⟩)) (sq_nonneg _)

#print axioms segment_square
#print axioms segment_loss

end YMCS.Peak.Lattice
