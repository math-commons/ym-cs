import PeakClearPath
/-!
# Curvature control along arbitrary unit Lipschitz link masks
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

structure Mask (h : ℝ) (χ : Site M → ℝ) : Prop where
  size : ∀ x, |χ x| ≤ 1
  step : ∀ x i, |χ (Torus.step x i)-χ x| ≤ h

def fade (U : Field M) (r : ℝ) (χ : Site M → ℝ) : Field M :=
  fun e => part r (χ e.1) (U e)

def fadeCost (b : ℝ) := 46*b^2+2*b+1

lemma fadeCost_one (hb : 0 < b) : 1 ≤ fadeCost b := by
  unfold fadeCost
  linarith only [sq_nonneg b,hb]

theorem Mask.fade_link (f₀ : Mask h χ) (link : LinkCap U h b) (hh : 0 < h)
    (hb : 0 < b) (sm : b*h ≤ 1) : LinkCap (fade U (b*h) χ) h (4*b) := by
  intro x i
  rw [mul_assoc]
  exact part_size (link x i) (by positivity) sm (f₀.size x)

theorem Mask.fade_cap (f₀ : Mask h χ) (link : LinkCap U h b) (cap : Cap U h)
    (hh : 0 < h) (hb : 0 < b) (sm : b*h ≤ 1) (x : Site M) (i j : Axis) :
    op.d (Torus.face (fade U (b*h) χ) x i j) 1 ≤ fadeCost b*h^2 := by
  let T (U : Field M) (i j : Axis) := chord (U (x,i)*U (Torus.step x i,j))
  have path (i j : Axis) : ‖T (fade U (b*h) χ) i j - χ x • T U i j‖ ≤
      23*(b*h)^2+h*(b*h) :=
    part_path (link x i) (link (Torus.step x i) j) (by positivity) sm
      (f₀.size x) (f₀.size _) (f₀.step x i)
  have z : ‖χ x • T U i j - χ x • T U j i‖ ≤ h^2 := by
    rw [← smul_sub,norm_smul,Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) (f₀.size x)).trans ?_
    unfold T
    rw [chord_diff,← face_paths]
    exact cap x i j
  rw [face_paths,← chord_diff]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (χ x • T U i j) _).trans ?_
  have e := path j i
  rw [norm_sub_rev] at e
  exact (add_le_add (path i j) ((norm_sub_le_norm_sub_add_norm_sub _ (χ x • T U j i) _).trans
    (add_le_add z e))).trans_eq (by unfold fadeCost; ring)

#print axioms Mask.fade_link
#print axioms Mask.fade_cap

end YMCS.Peak.Lattice
