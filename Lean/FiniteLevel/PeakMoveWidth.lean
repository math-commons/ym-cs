import PeakMoveResult
/-!
# A direct derivative bound on the shifted smoothed dual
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

lemma Width.before_shift (p : Width U h t n) (cap : Cap U h) (hh : 0 < h)
    (ht : 0 < t) (sm : t ≤ 1) (i j : Axis) :
    let J := box (direct U) n
    let w := J (J (dual U h j))
    ‖direct U i w-w‖ ≤ h*(14/t) := by
  intro J w
  have e := box_bounds p.pos hh (by norm_num) (cap.uniform hh)
  have u := (e.twice.deriv i (dual U h j)).trans
    (mul_le_of_le_one_right e.high (cap.dual_le hh j))
  have price₀ := (average_prices Axis ht sm (by norm_num : (0:ℝ) ≤ 2) p.low p.high).2.1
  rw [show rate Axis 2 = 14 by norm_num [rate,Axis]] at price₀
  have eq : direct U i w-w = h • diff h (direct U i) w := by
    rw [diff_eq,D,smul_inv_smul₀ hh.ne']
  rw [eq,norm_smul,Real.norm_eq_abs,abs_of_pos hh]
  exact mul_le_mul_of_nonneg_left (u.trans ((le_div_iff₀ ht).mpr price₀)) hh.le

theorem Width.shifted (p : Width U h t n) (cap : Cap U h) (hh : 0 < h)
    (ht : 0 < t) (sm : t ≤ 1) (i j : Axis) :
    ‖direct U i (trial U h n j) - trial U h n j‖ ≤ h*(42/t) := by
  let J := box (direct U) n
  let w := J (J (dual U h j))
  have a : ‖trial U h n j - w‖ ≤ h*(14/t) := p.before_shift cap hh ht sm j j
  have b : ‖direct U i w-w‖ ≤ h*(14/t) := p.before_shift cap hh ht sm i j
  have c := norm_sub_le_norm_sub_add_norm_sub (direct U i (trial U h n j)) (direct U i w)
    (trial U h n j)
  rw [← map_sub,LinearIsometryEquiv.norm_map] at c
  have d := norm_sub_le_norm_sub_add_norm_sub (direct U i w) w (trial U h n j)
  rw [norm_sub_rev w] at d
  exact c.trans ((add_le_add a (d.trans (add_le_add b a))).trans_eq (by ring))

#print axioms Width.before_shift
#print axioms Width.shifted

end YMCS.Peak.Lattice
