import LegReach

namespace YMCS.Ward.Path
open Torus Torus.Prediction
open SpatialCost AbsoluteSeries RowSubstitution AbsoluteComposition
open scoped Classical
noncomputable section

variable {M : Shape}
def length (z y : Site M) := ∑ i, ((offset y z i).natAbs : ℝ)

theorem self (z : Site M) : length z z = 0 := by simp [length,offset]

theorem comm (z y : Site M) : length z y = length y z := by
  unfold length
  apply Finset.sum_congr rfl
  intro i _
  rw [offset,offset,← neg_sub (y i) (z i),ZMod.natAbs_valMinAbs_neg]

theorem triangle (x y z : Site M) : length x z ≤ length x y + length y z := by
  unfold length
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  unfold offset
  rw [← sub_add_sub_cancel (x i) (y i) (z i)]
  exact_mod_cast (ZMod.natAbs_valMinAbs_add_le _ _).trans (Int.natAbs_add_le _ _)

structure Point (M : Shape) (t : ℝ) where
  get : Site M

instance (t : ℝ) : Finite (Point M t) :=
  Finite.of_injective Point.get (fun a b h => by cases a; cases b; congr)

instance (t : ℝ) : PseudoMetricSpace (Point M t) where
  dist a b := |t| * length a.get b.get
  dist_self a := by rw [self,mul_zero]
  dist_comm a b := by rw [comm]
  dist_triangle a b c := by
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (triangle _ _ _) (abs_nonneg _)

def locate (z : Site M) : Point M 1 := ⟨z⟩

theorem actualGrid (M : Shape) : Grid (locate (M := M)) := by
  constructor
  · intro z i
    change |(1 : ℝ)| * length (z+d M i) z ≤ _
    rw [abs_one,one_mul,length,Finset.sum_eq_single i]
    · simp only [offset,Pi.add_apply,add_sub_cancel_left,d,Pi.single_eq_same]
      rw [ZMod.valMinAbs_natAbs_eq_min]
      have h : (1 : ZMod (M i).val).val ≤ 1 := by
        rw [← Nat.cast_one (R := ZMod (M i).val),ZMod.val_natCast]
        exact Nat.mod_le _ _
      exact_mod_cast (min_le_left _ ((M i).val - (1 : ZMod (M i).val).val)).trans h
    · intro j _ h
      simp [offset,d,Pi.single_eq_of_ne h]
    · simp
  · intro o z i
    change _ ≤ |(1 : ℝ)| * length _ _
    rw [abs_one,one_mul,length]
    exact Finset.single_le_sum (f := fun j => ((offset o z j).natAbs : ℝ))
      (fun _ _ => by positivity) (Finset.mem_univ i)

def resize (t : ℝ) (x : Point M 1) : Point M t := ⟨x.get⟩

theorem scaled {t : ℝ} (ht : 0 ≤ t) (x y : Point M 1) :
    dist (resize t x) (resize t y) = t * dist x y := by
  change |t| * length _ _ = t * (|(1 : ℝ)| * length _ _)
  rw [abs_of_nonneg ht,abs_one,one_mul]
  rfl

end
end YMCS.Ward.Path
