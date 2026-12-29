import SpanCorners
/-!
# The two-time signed criterion through a finite reach and translated Wilson grids
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.ThinDisk.Bridge
open Torus Torus.ObservationGrid Five Five.Exterior Five.Exterior.Slab InfiniteBox
open OneSquare OneSquare.Thin LimitRank Torus.ShortTrace
variable {p r n m K i j L l : ℕ} {x y t s h d D B R C b ε z : ℝ}
variable {F : Box} {f g : ℝ → ℝ} {X w : ℕ → ℝ}
open Arc FiveBox FiveBox.CapSignal

variable {P : Period → ℝ}

lemma positive (r : ℕ) : 0 < threshold r := depth_pos _ _

theorem input (o : 0 < r) (g : threshold r ≤ n) (a : Candidate 1 l P)
    (j : 0 < R) (w : HeatList (fun s => Five.box P R s 2 2) X)
    (u : mass (Exterior.thermal X (aspect n)) ≤ testPrice r) : ThermalBound.Scalar l r := by
  have i := (positive r).trans_le g
  have p : 0 < 4*R := by positivity
  have b := unpriced one_pos a p
  have w' : HeatList (fun s => box P (4*R) (s/4) (1/2) (1/2)) X := by
    simpa only [Five.box,show ∀ s : ℝ, s/4*(4*R) = s*R from fun _ => by ring,
      show 1/2*(4*R) = 2*R by ring] using w
  have z := Short.of_heat b w' (aspect_pos n) ((thin i).trans (by norm_num)) u
  exact physical o g a p z

theorem partition_input (o : 0 < r) (g : threshold r ≤ n)
    (u : passes l n (testPrice r)) : ThermalBound.Scalar l r := by
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  obtain ⟨m,x⟩ := read_bound u p
  have j := scale_pos (regularGrid m) n
  obtain ⟨Y,w⟩ := (unpriced one_pos p j).lists two_pos two_pos
  exact input o g p j w ((at_most_count w (aspect_pos n)).trans x)

theorem pinned_input (o : 0 < r) (g : threshold r ≤ n)
    (u : pinned l r n) : ThermalBound.Scalar l r := by
  obtain ⟨m,v⟩ := u
  obtain ⟨P,p,_⟩ := Descent.common_profile (l:ℤ) one_pos
  have j := scale_pos (regularGrid m) n
  obtain ⟨Y,w⟩ := (unpriced one_pos p j).lists two_pos two_pos
  have d := one_div_pos.mpr (testPrice_pos r)
  have y := Wall.share_limit p d v w
  have b := le_of_mul_le_mul_left (y.trans
    (by rw [one_div,inv_mul_cancel₀ (testPrice_pos r).ne'] :
      (1:ℝ) ≤ 1/testPrice r*testPrice r)) d
  exact input o g p j w b

theorem partition_iff (o : 0 < r) (g : threshold r ≤ n) :
    passes l n (testPrice r) ↔ ThermalBound.Scalar l r := by
  have i := (positive r).trans_le g
  refine ⟨partition_input o g,fun h => ?_⟩
  have b : (r:ℝ) < testPrice r := by unfold testPrice; linarith
  obtain ⟨m,q⟩ := (late_bound h b (n:=n) (thin i)).exists
  exact ⟨m,q.frequently⟩

theorem wall_iff (o : 0 < r) (g : threshold r ≤ n) :
    pinned l r n ↔ ThermalBound.Scalar l r := by
  have i := (positive r).trans_le g
  refine ⟨pinned_input o g,fun s => ?_⟩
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

#print axioms input
#print axioms partition_input
#print axioms pinned_input
#print axioms partition_iff
#print axioms wall_iff
#print axioms criterion
end YMCS.Marked.FiniteLevel.ThinDisk.Bridge
