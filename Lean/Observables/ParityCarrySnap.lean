import ParityCarryMarks
/-!
# A separation estimate valid even after the insertions enter adjacent cells
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ} {N M : Shape}

/-- The two observations lie on opposite sides of the periodic seam.
Even when their separation in lattice units is below one, rounding down
does not put both marks on the same site. -/
theorem seam (q : ℕ+) (n : 4 ≤ q.val) {t : ℝ} (a : 0 < t) (b : t < 1/4) :
    t*q.val ≤ (((snap q (1-t) - snap q t).valMinAbs).natAbs:ℝ) := by
  letI : NeZero q.val := ⟨q.ne_zero⟩
  have v : (4:ℝ) ≤ q.val := by exact_mod_cast n
  have p : 0 < (q.val:ℝ) := by positivity
  let x := ⌊t*q.val⌋₊
  let y := ⌊(1-t)*q.val⌋₊
  have u : (x:ℝ) ≤ t*q.val := Nat.floor_le (by positivity)
  have z : (y:ℝ) ≤ (1-t)*q.val := Nat.floor_le (mul_nonneg (by linarith) p.le)
  have h : (1-t)*q.val < (y:ℝ)+1 := Nat.lt_floor_add_one _
  have j : t*q.val < 1/4*(q.val:ℝ) := mul_lt_mul_of_pos_right b p
  have r : 0 < t*q.val := mul_pos a p
  have f : x ≤ y := by exact_mod_cast (show (x:ℝ) ≤ y by linarith)
  have w : y < q.val := by exact_mod_cast (show (y:ℝ) < q.val by linarith)
  have e : snap q (1-t) - snap q t = ((y-x:ℕ):ZMod q.val) := by
    rw [Nat.cast_sub f]
    simp only [snap,Int.fract_eq_self.mpr (show 0 ≤ t ∧ t < 1 from ⟨a.le,by linarith⟩),
      Int.fract_eq_self.mpr (show 0 ≤ 1-t ∧ 1-t < 1 from ⟨by linarith,by linarith⟩)]
    rfl
  rw [e,ZMod.valMinAbs_natAbs_eq_min,ZMod.val_natCast_of_lt (by omega),
    Nat.cast_min,Nat.cast_sub (show y-x ≤ q.val by omega),Nat.cast_sub f]
  exact le_min (by linarith) (by linarith)

lemma snapped_length (hL : 0 < L) (m : ℕ+) (t : 4 ≤ (N 2).val) :
    fraction m * (N 2).val ≤ Ward.Path.length
      (address N (sites L (fraction m)).2 1) (address N (sites L (fraction m)).2 0) := by
  rw [Ward.Path.length]
  refine le_trans ?_ (single_le_sum (f:=fun i =>
    ((Ward.Path.offset (address N (sites L (fraction m)).2 0)
      (address N (sites L (fraction m)).2 1) i).natAbs:ℝ))
      (fun _ _ => by positivity) (mem_univ (2:Axis)))
  exact seam _ t (geom m hL).time (geom m hL).short

lemma snap_exact (q : ℕ+) (x : ZMod q.val) : snap q (x.val / (q.val:ℝ)) = x := by
  have v : (0:ℝ) < q.val := by positivity
  letI : NeZero q.val := ⟨q.ne_zero⟩
  have u : (x.val:ℝ) / q.val < 1 := (div_lt_one v).mpr (by exact_mod_cast ZMod.val_lt x)
  rw [snap,Int.fract_eq_self.mpr ⟨by positivity,u⟩,div_mul_cancel₀ _ v.ne',Nat.floor_natCast,
    ZMod.natCast_zmod_val]

lemma positions (m : ℕ+) (j : ℕ) (hL : 0 < L) :
    address (grid m j hL).sides (sites L (fraction m)).2 = (obs m j hL).node := by
  rw [← exact_sites]
  funext a i
  let x := (obs m j hL).node a i
  let q := (grid m j hL).sides i
  change snap q ((x.val:ℝ) / q.val + ((0:ℤ):ℝ)) = x
  rw [Int.cast_zero,add_zero]
  exact snap_exact q x

#print axioms seam
#print axioms snapped_length
#print axioms positions
end YMCS.Torus.ParityClover.Grid
end
