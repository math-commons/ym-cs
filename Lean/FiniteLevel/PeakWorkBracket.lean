import PeakWorkRemainder
/-!
# Size and first spatial differences of the bracket probe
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

lemma lieBracket_cost (u v : Colour.Triple) :
    ‖lieBracket u v‖ ≤ 2*‖u‖*‖v‖ := by
  rw [← lie_isometry,bracket_lie]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_mul_le _ _) (norm_mul_le _ _)).trans_eq
    (by rw [lie_isometry,lie_isometry];ring))

lemma lieBracket_change (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (f : ‖u-w‖ ≤ r) (g₀ : ‖v-z‖ ≤ r) :
    ‖lieBracket u v - lieBracket w z‖ ≤ 4*r := by
  have eq : lieBracket u v - lieBracket w z = lieBracket u (v-z) + lieBracket (u-w) z := by
    apply Colour.faithful
    rw [lie_sub,Colour.plus,bracket_lie,bracket_lie,bracket_lie,bracket_lie,lie_sub,lie_sub]
    noncomm_ring
  rw [eq]
  have y := mul_le_mul_of_nonneg_right hu (norm_nonneg (v-z))
  have q₀ := mul_le_mul_of_nonneg_left hz (norm_nonneg (u-w))
  refine (norm_add_le _ _).trans ?_
  linarith only [lieBracket_cost u (v-z),lieBracket_cost (u-w) z,y,q₀,f,g₀]

theorem SmoothProbe.flat (p : SmoothProbe U h L V) (link : LinkCap U h b)
    (hh : 0 < h) (hb : 0 ≤ b) (x : Site M) (i j : Axis) :
    ‖V j (Torus.step x i)-V j x‖ ≤ h*(L+2*b) := by
  have e := (turn_small (U (x,i)) (V j (Torus.step x i))).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left (link x i) (by norm_num))
      (p.size j _) (norm_nonneg _) (by positivity))
  rw [norm_sub_rev] at e
  exact (norm_sub_le_norm_sub_add_norm_sub _ (transport U i (V j) x) _).trans
    ((add_le_add e (p.drift i j x)).trans_eq (by ring))

theorem SmoothProbe.square_size (p : SmoothProbe U h L V) (i : Axis) (x : Site M) :
    ‖squareFace V i x‖ ≤ 2 := by
  refine (lieBracket_cost _ _).trans ?_
  have a := p.size (i+1) x
  have d := p.size (i+2) x
  exact (mul_le_of_le_one_right (by positivity) d).trans (mul_le_of_le_one_right
    (by norm_num) a)

#print axioms lieBracket_change
#print axioms SmoothProbe.flat
#print axioms SmoothProbe.square_size

end YMCS.Peak.Lattice
