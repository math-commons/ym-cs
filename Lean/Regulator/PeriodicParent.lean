import CellPower

namespace YMCS.Ward.Path
open Torus Torus.Cells
open scoped Classical
noncomputable section
variable (l : ℕ+) {M : Shape}

lemma floor_step (x y : ℕ) : x/l.val - y/l.val ≤ x-y := by
  have g := Nat.mul_div_le x l.val
  have h : y < l.val * (y / l.val + 1) := by
    rw [mul_comm,← Nat.div_lt_iff_lt_mul l.pos]
    omega
  have k : x-y ≤ l.val * (x-y) := Nat.le_mul_of_pos_left _ l.pos
  by_contra! e
  have a : y/l.val+1+(x-y) ≤ x/l.val := by omega
  have b := Nat.mul_le_mul_left l.val a
  rw [mul_add] at b
  omega

lemma at_parent (x : Site (fine l M)) (i : Axis) :
    (parent l M x i).val = (x i).val / l.val :=
  ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul l.pos).mpr
    (by rw [mul_comm]; exact (x i).val_lt))

lemma parent_axis (x y : Site (fine l M)) (i : Axis) (h : (y i).val ≤ (x i).val) :
    (offset (parent l M y) (parent l M x) i).natAbs ≤ (offset y x i).natAbs := by
  have u : (parent l M y i).val ≤ (parent l M x i).val := by
    rw [at_parent,at_parent]
    exact Nat.div_le_div_right h
  rw [offset,offset,ZMod.valMinAbs_natAbs_eq_min,ZMod.valMinAbs_natAbs_eq_min,
    ZMod.val_sub u,ZMod.val_sub h,at_parent,at_parent]
  change min _ _ ≤ min _ (l.val * (M i).val - _)
  apply min_le_min (floor_step _ _ _)
  have e := floor_step l ((y i).val + l.val*(M i).val) (x i).val
  rw [Nat.add_mul_div_left _ _ l.pos] at e
  have g := Nat.div_le_div_right (c := l.val) h
  omega

def projectPoint (x : Point (fine l M) 1) := locate (parent l M x.get)

/-- Nonexpansion in unscaled fine units, including jumps at the
fundamental-domain boundary. -/
theorem parent_lip (x y : Point (fine l M) 1) :
    dist (projectPoint l x) (projectPoint l y) ≤ dist x y := by
  change |(1:ℝ)| * length (parent l M x.get) (parent l M y.get) ≤ |(1:ℝ)| * length x.get y.get
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) (by norm_num)
  rcases le_total (y.get i).val (x.get i).val with h|h
  · exact_mod_cast parent_axis l x.get y.get i h
  have e := parent_axis l y.get x.get i h
  simp only [offset] at e ⊢
  rw [← neg_sub,ZMod.natAbs_valMinAbs_neg,← neg_sub (y.get i),ZMod.natAbs_valMinAbs_neg]
  exact_mod_cast e

end
end YMCS.Ward.Path
