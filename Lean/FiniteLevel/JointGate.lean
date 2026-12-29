import JointPhysical
/-!
# Independent ceilings on the input mass and resulting thermal rank
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Collective
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}

variable {S : ℝ}
open Recenter Arc
open FiveBox FiveBox.CapSignal
open Pack (finiteRank fence)
lemma gate (o : 0 < r) (q : j ≤ r) (a : depth j r ≤ n) (h : C ≤ testPrice j)
    (w : passes l n C ∨ fence l n C) : ThermalBound.Scalar l r := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  rcases w with u|⟨z,m,v⟩
  · obtain ⟨m,x⟩ := read_bound u p
    have i := scale_pos (regularGrid m) n
    obtain ⟨Y,b⟩ := (unpriced one_pos p i).lists two_pos two_pos
    exact input o q a p i b
      ((at_most_count b (aspect_pos n)).trans (x.trans h))
  have i := scale_pos (regularGrid m) n
  obtain ⟨Y,b⟩ := (unpriced one_pos p i).lists two_pos two_pos
  have d := one_div_pos.mpr z
  have y := Wall.share_limit p d v b
  have k := le_of_mul_le_mul_left (y.trans
    (by rw [one_div,inv_mul_cancel₀ z.ne'] : (1:ℝ) ≤ 1/C*C)) d
  exact input o q a p i b (k.trans h)



def threshold (r : ℕ) := depth r r

theorem partition_iff (o : 0 < r) (g : threshold r ≤ n) :
    passes l n (testPrice r) ↔ ThermalBound.Scalar l r := by
  have i := (positive r r).trans_le g
  refine ⟨fun w => gate o le_rfl g le_rfl (Or.inl w),fun h => ?_⟩
  have b : (r:ℝ) < testPrice r := by unfold testPrice; linarith
  obtain ⟨m,q⟩ := (late_bound h b (n:=n) (thin i)).exists
  exact ⟨m,q.frequently⟩

theorem wall_iff (o : 0 < r) (g : threshold r ≤ n) :
    pinned l r n ↔ ThermalBound.Scalar l r := by
  have i := (positive r r).trans_le g
  refine ⟨fun w => gate o le_rfl g le_rfl (Or.inr ⟨testPrice_pos _,w⟩),fun s => ?_⟩
  obtain ⟨m,z⟩ := (late_bound s (show (r:ℝ) < r+1/4 by linarith) (n:=n) (thin i)).exists
  have p := testPrice_pos r
  have b : 1/testPrice r*((r:ℝ)+1/4) < 1 := by
    rw [one_div,inv_mul_eq_div,div_lt_one p]
    unfold testPrice
    linarith
  exact ⟨m,((z.and (part_positive _ (grid_even m) l n 2)).mono
    fun _ t => Wall.bound_win_below (one_div_pos.mpr p) b t.1 t.2).frequently⟩

theorem criterion (o : 0 < r) (g : threshold r ≤ n) :
    Arc.either l r n ↔ ThermalBound.Scalar l r := by
  rw [Arc.either,partition_iff o g,wall_iff o g,or_self]

#print axioms gate
#print axioms partition_iff
#print axioms wall_iff
#print axioms criterion
end YMCS.Marked.FiniteLevel.ThinDisk.Collective
