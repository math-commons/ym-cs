import TorusPowers
import CellResidual

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

open Finset Torus.Cells Torus.Schur.Estimate
variable (l : ℕ+) {M : Shape}

def ratio := (l.val : ℝ)⁻¹

lemma ratio_pos : 0 < ratio l := by unfold ratio; positivity

lemma ratio_one : ratio l ≤ 1 :=
  inv_le_one_of_one_le₀ (by exact_mod_cast l.property)

lemma ordered (x y : Site M) (i : Axis) (h : (y i).val ≤ (x i).val) :
    (offset (Cells.start l y) (Cells.start l x) i).natAbs =
      l.val * (offset y x i).natAbs := by
  have h' : (Cells.start l y i).val ≤ (Cells.start l x i).val := by
    rw [start_val,start_val]
    exact Nat.mul_le_mul_left _ h
  rw [offset,offset,ZMod.valMinAbs_natAbs_eq_min,ZMod.valMinAbs_natAbs_eq_min,
    ZMod.val_sub h',ZMod.val_sub h,start_val,start_val]
  change min _ (l.val * (M i).val - _) = _
  rw [← Nat.mul_sub,← Nat.mul_sub]
  exact (Monotone.map_min (f := fun n => l.val * n)
    (fun _ _ h => Nat.mul_le_mul_left _ h)).symm

lemma distance (x y : Site M) (i : Axis) :
    (offset (Cells.start l y) (Cells.start l x) i).natAbs =
      l.val * (offset y x i).natAbs := by
  rcases le_total (y i).val (x i).val with h|h
  · exact ordered l x y i h
  have same (N : Shape) (a b : Site N) :
      (offset a b i).natAbs = (offset b a i).natAbs := by
    rw [offset,offset,← neg_sub (a i) (b i),ZMod.natAbs_valMinAbs_neg]
  rw [same,same M y x,ordered l y x i h]

def corner (x : Point M 1) : Point (fine l M) (ratio l) :=
  resize _ (locate (Cells.start l x.get))

theorem isometry (M : Shape) : Isometry (corner (M := M) l) := by
  apply Isometry.of_dist_eq
  intro x y
  rw [corner,corner,scaled (ratio_pos l).le]
  change ratio l * (|(1:ℝ)| * length (Cells.start l x.get) (Cells.start l y.get)) =
    |(1:ℝ)| * length x.get y.get
  rw [abs_one,one_mul,one_mul,length,length,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [distance,Nat.cast_mul,ratio,inv_mul_cancel_left₀ (by positivity)]

theorem to_parent (x : Site (fine l M)) (i : Axis) :
    (offset (Cells.start l (parent l M x)) x i).natAbs ≤ l.val := by
  have h : (parent l M x i).val = (x i).val / l.val := by
    rw [parent]
    exact ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul l.property).mpr
      (by rw [mul_comm]; exact (x i).val_lt))
  have e : (Cells.start l (parent l M x) i).val ≤ (x i).val := by
    rw [start_val,h]; exact Nat.mul_div_le _ _
  rw [offset,ZMod.valMinAbs_natAbs_eq_min,ZMod.val_sub e,start_val,h]
  apply (min_le_left _ _).trans
  rw [← Nat.mod_eq_sub_mul_div]
  exact (Nat.mod_lt _ l.property).le

theorem distance_corner (x : Site (fine l M)) :
    dist (corner l (locate (parent l M x))) (resize (ratio l) (locate x)) ≤ 3 := by
  rw [dist_comm,corner,scaled (ratio_pos l).le]
  change ratio l * (|(1:ℝ)| * length x (Cells.start l (parent l M x))) ≤ 3
  rw [abs_one,one_mul,length,mul_sum]
  calc
    _ ≤ ∑ _ : Axis, (1:ℝ) := sum_le_sum fun i _ => by
      have h : ((offset (Cells.start l (parent l M x)) x i).natAbs : ℝ) ≤ l.val := by
        exact_mod_cast to_parent l x i
      exact (mul_le_mul_of_nonneg_left h (ratio_pos l).le).trans_eq (inv_mul_cancel₀ (by positivity))
    _ = 3 := by simp [Axis]

end
end YMCS.Ward.Path
