import PeakChordLoss
/-!
# A uniform speed estimate and a second order estimate for increments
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

theorem chord_speed (a : op.d f g ≤ 1/2) (ht : |t| ≤ 1) (s : ℝ) :
    op.d (chordLink g f t) (chordLink g f s) ≤ 4* |t-s| * op.d f g := by
  have z := GaugeCover.normalize_bound (chord_read g f t) (chord_read g f s)
  rw [segment_dist] at z
  have e := mul_le_mul_of_nonneg_right (segment_lower a ht)
    (show 0 ≤ op.d (chordLink g f t) (chordLink g f s) from norm_nonneg _)
  linarith only [e,z]

theorem chord_variation (a : op.d f g ≤ 1/2)
    (hs : 0 ≤ s) (hs₁ : s ≤ 1) (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    ‖(chordLink g f t).val - (chordLink g f s).val - (t-s) • (f.val-g.val)‖ ≤
      5* |t-s| * (op.d f g)^2 := by
  have v := (abs_of_nonneg ht).le.trans ht₁
  have low : |1 - ‖segmentQ g f t‖| ≤ op.d f g := by
    have b := (abs_norm_sub_norm_le _ _).trans_eq (segment_dist g f 0 t)
    rw [show segmentQ g f 0 = g.val by simp [segmentQ],unit_norm,sub_zero,abs_sub_comm] at b
    exact b.trans (mul_le_of_le_one_left (norm_nonneg _) v)
  have e := mul_le_mul low (chord_speed a v s) (norm_nonneg _)
    (show 0 ≤ op.d f g from norm_nonneg _)
  let A := (chordLink g f t).val
  let B := (chordLink g f s).val
  have eq : A - B - (t-s) • (f.val-g.val) =
      (1-‖segmentQ g f t‖) • (A-B) + (‖segmentQ g f s‖-‖segmentQ g f t‖) • B := by
    have d := segment_change g f s t
    rw [chord_read g f t,chord_read g f s] at d
    rw [← d]
    unfold A B
    module
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,unit_norm,mul_one,
    abs_sub_comm ‖segmentQ g f s‖]
  exact (add_le_add e (segment_loss a hs hs₁ ht ht₁)).trans_eq (by ring)

#print axioms chord_speed
#print axioms chord_variation

end YMCS.Peak.Lattice
