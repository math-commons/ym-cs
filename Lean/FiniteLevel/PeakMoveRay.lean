import PeakMovePair
/-!
# Two adjacent increments have simultaneous full and projected expansions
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

def ray (a : ℝ) (u w : Colour.Triple) := arc u a * arc w a
def rayJet (a : ℝ) (u w v : Colour.Triple) :=
  a • (Colour.lie u + Colour.lie w) + project (a^2 • (Colour.lie u * Colour.lie v))

lemma ray_near (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ha : |a| ≤ h) (small : h ≤ 1) :
    op.d (ray a u w) 1 ≤ 4*h := by
  have e := op.triangle (arc u a * arc w a) (arc w a) 1
  rw [show op.d (arc u a * arc w a) (arc w a) = op.d (arc u a) 1 by
    simpa using op.right (arc w a) (arc u a) 1] at e
  exact e.trans ((add_le_add (inc_le hu ha small) (inc_le hw ha small)).trans_eq (by ring))

lemma ray_minus (a : ℝ) (u w : Colour.Triple) :
    (ray a u w).val - 1 = inc a u + inc a w + inc a u * inc a w := by
  change (arc u a).val * (arc w a).val - 1 = _
  unfold inc
  noncomm_ring

theorem ray_linear (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ha : |a| ≤ h) (small : h ≤ 1)
    (d : ‖w-v‖ ≤ h*L) :
    ‖(ray a u w).val - 1 - a • (Colour.lie u + Colour.lie v)‖ ≤ (8+L)*h^2 := by
  have z := (abs_nonneg _).trans ha
  have b₁ := (norm_mul_le _ _).trans (mul_le_mul (inc_le hu ha small)
    (inc_le hw ha small) (norm_nonneg _) (by positivity))
  rw [ray_minus,smul_add,add_sub_right_comm,add_sub_add_comm]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (inc_error hu ha small) (translated_linear hw ha small d))) b₁).trans_eq
    (by ring))

theorem ray_skew (hu : ‖u‖ ≤ 1) (hw : ‖w‖ ≤ 1) (ha : |a| ≤ h) (small : h ≤ 1)
    (d : ‖w-v‖ ≤ h*L) :
    ‖project ((ray a u w).val - 1) - rayJet a u w v‖ ≤ (8+L)*h^3 := by
  have b₁ := (project_le _).trans (inc_pair hu hw ha small d)
  rw [ray_minus,map_add,map_add,rayJet,smul_add,add_sub_add_comm,add_sub_add_comm,← map_sub]
  exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
    (add_le_add (arc_skew hu ha) (arc_skew hw ha))) b₁).trans_eq (by ring))

#print axioms ray_linear
#print axioms ray_skew

end YMCS.Peak.Lattice
