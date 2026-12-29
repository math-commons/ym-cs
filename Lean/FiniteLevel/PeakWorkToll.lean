import PeakWorkBracket
/-!
# Each translated bracket increment has a compact physical cost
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

def variationCost (R L b : ℝ) := volumeCost R * (4*(L+2*b))

lemma LocalProbe.bracket_off (p : LocalProbe V o h R) (i : Axis)
    (e : R < radius h o x) : squareFace V i x = 0 := by
  rw [squareFace,p _ _ e,p _ _ e,bracket_zero]

theorem LocalProbe.bracket_price (s₀ : LocalProbe V o h R) (p : SmoothProbe U h L V)
    (hh : 0 < h) (sm : h ≤ 1) (hr : 0 ≤ R) (i : Axis) :
    oneMass h (squareFace V i) ≤ volumeCost R*2 :=
  oneMass_local hh sm hr (by norm_num) (p.square_size _)
    (fun _ hx => s₀.bracket_off i (by linarith))

theorem LocalProbe.forward (s₀ : LocalProbe V o h R) (p : SmoothProbe U h L V)
    (link : LinkCap U h b) (hh : 0 < h) (sm : h ≤ 1) (hr : 0 ≤ R) (hl : 0 ≤ L)
    (hb : 0 ≤ b) (i j : Axis) :
    oneMass h (delta i (squareFace V j)) ≤ variationCost R L b * h := by
  refine le_trans (b:=volumeCost R*(4*(h*(L+2*b)))) ?_ (by unfold variationCost; exact le_of_eq (by ring))
  refine oneMass_local hh sm hr (by positivity) (o:=o) ?_ ?_
  · intro x
    exact lieBracket_change (p.size _ _) (p.size _ _) (p.flat link hh hb x i (j+1))
      (p.flat link hh hb x i (j+2))
  intro x hx
  have e := (abs_le.mp ((radius_radial hh o).step x i)).1
  have z : R < radius h o (x+Prediction.d M i) := by
    change R < radius h o (Torus.step x i)
    linarith only [hx,e]
  rw [delta,jump,s₀.bracket_off _ z,s₀.bracket_off j (by linarith),sub_zero]

lemma oneMass_reverse (h : ℝ) (w : Uniform M) (i : Axis) :
    oneMass h (deltaStar i w) = oneMass h (delta i w) := by
  have e : slide (Prediction.d M i) (deltaStar i w) = - delta i w := by
    funext x
    rw [slide,deltaStar,delta,Pi.neg_apply,jump,jump,add_neg_cancel_right,neg_sub]
  rw [← oneMass_slide h (deltaStar i w) (Prediction.d M i),e]
  simp [oneMass]

#print axioms LocalProbe.bracket_price
#print axioms LocalProbe.forward
#print axioms oneMass_reverse

end YMCS.Peak.Lattice
