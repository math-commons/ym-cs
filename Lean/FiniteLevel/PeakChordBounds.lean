import PeakChordSpeed
/-!
# Position, speed and linear approximation in a common small-link chart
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

structure Interval (s t : ℝ) : Prop where
  left : 0 ≤ s
  order : s ≤ t
  right : t ≤ 1

lemma Interval.pos (p : Interval s t) : 0 ≤ t := p.left.trans p.order
lemma Interval.small (p : Interval s t) : s ≤ 1 := p.order.trans p.right
lemma Interval.diff (p : Interval s t) : 0 ≤ t-s := sub_nonneg.mpr p.order
lemma Interval.prefix (p : Interval s t) : Interval 0 s := ⟨le_rfl,p.left,p.small⟩

structure Ends (r : ℝ) (g f : SU) : Prop where
  start : op.d g 1 ≤ r
  last : op.d f 1 ≤ r

lemma Ends.pos (p : Ends r g f) : 0 ≤ r := (norm_nonneg _).trans p.start

lemma Ends.close (p : Ends r g f) : op.d f g ≤ 2*r := by
  have z : op.d 1 g ≤ r := (norm_sub_rev _ _).trans_le p.start
  exact (op.triangle _ 1 _).trans ((add_le_add p.last z).trans_eq (two_mul _).symm)

theorem Ends.speed (p : Ends r g f) (sm : r ≤ 1/4) (u₀ : Interval s t) :
    op.d (chordLink g f t) (chordLink g f s) ≤ 8*(t-s)*r := by
  have d := u₀.diff
  have z := chord_speed (p.close.trans (by linarith)) ((abs_of_nonneg u₀.pos).le.trans u₀.right) s
  rw [abs_of_nonneg d] at z
  exact z.trans ((mul_le_mul_of_nonneg_left p.close (by positivity)).trans_eq (by ring))

theorem Ends.position (p : Ends r g f) (sm : r ≤ 1/4) (u₀ : Interval 0 t) :
    op.d (chordLink g f t) 1 ≤ 9*r := by
  have z := p.speed sm u₀
  rw [chord_zero,sub_zero] at z
  refine (op.triangle _ g _).trans ?_
  linarith only [z,p.start,mul_le_of_le_one_left p.pos u₀.right]

theorem Ends.linear (p : Ends r g f) (sm : r ≤ 1/4) (u₀ : Interval s t) :
    ‖(chordLink g f t).val - (chordLink g f s).val - (t-s) • (f.val-g.val)‖ ≤
      20*(t-s)*r^2 := by
  have d := u₀.diff
  have z := chord_variation (p.close.trans (by linarith)) u₀.left u₀.small u₀.pos u₀.right
  rw [abs_of_nonneg d] at z
  exact z.trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) p.close 2)
    (by positivity)).trans_eq (by ring))

#print axioms Ends.speed
#print axioms Ends.position
#print axioms Ends.linear

end YMCS.Peak.Lattice
