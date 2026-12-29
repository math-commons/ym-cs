import BoxWordCycle

/-!
# Physical positions stay inside the common slab in the continuum limit
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Real
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
    {T R : Finset Vertex} {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
variable {P : Plan m}

def Room (P : Plan m) (c : ℕ) :=
  0 < c ∧ ∀ j i, 0 < P.pos j i ∧ P.pos j i < (c:ℝ)/3

def Valid (P : Plan m) := Function.Injective P.pos ∧ ∀ j i, 0 < P.pos j i

lemma Room.mono (h : Room P c) (v : c ≤ d) : Room P d :=
  ⟨h.1.trans_le v,fun j i => ⟨(h.2 j i).1,(h.2 j i).2.trans_le
    (div_le_div_of_nonneg_right (Nat.cast_le.mpr v) (by norm_num))⟩⟩

lemma Room.spin_room (h : Room P c) : Room (spin P) c :=
  ⟨h.1,fun j i => h.2 j (cyc i)⟩

lemma Valid.rooms (h : Valid P) : ∀ᶠ c in atTop, Room P c := by
  refine (eventually_gt_atTop 0).and (eventually_all.mpr fun j => eventually_all.mpr fun i => ?_)
  have t : Tendsto (fun n : ℕ => (n:ℝ)/3) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
  exact (t.eventually (eventually_gt_atTop (P.pos j i))).mono fun _ a => ⟨h.2 j i,a⟩

def Safe (P : Plan m) (c : ℕ) (w : Mesh 1) :=
  ∀ j i, 2 ≤ Shell.blocks (P.pos j i) w ∧ Shell.blocks (P.pos j i) w + 2 < cut w c

lemma Room.safe (h : Room P c) : ∀ᶠ w in BoxControl.fine, Safe P c w := by
  refine eventually_all.mpr fun j => eventually_all.mpr fun i => ?_
  obtain ⟨p,q⟩ := h.2 j i
  have v := Shell.block_length (r:=id) BoxControl.shrinks p
  have u := (Orbit.ticks_limit BoxControl.shrinks (by norm_num : (0:ℝ)<1/3)).mul_const (c:ℝ)
  have d := v.add (BoxControl.shrinks.mul_const 3)
  rw [zero_mul,add_zero] at d
  have t := BoxControl.shrinks.mul_const 1
  rw [zero_mul] at t
  filter_upwards [t.eventually_lt v p,d.eventually_lt u (by linarith)] with w a b
  let z := Shell.blocks (P.pos j i) w
  change w.a * 1 < w.a * (z:ℝ) at a
  change w.a * (z:ℝ) + w.a * 3 < w.a * (unit w:ℝ) * c at b
  have x : 1 < z := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp a
  rw [← mul_add,mul_assoc] at b
  have y : z + 3 < unit w*c := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp b
  change 2 ≤ z ∧ z+2 < _
  unfold BoxControl.cut
  omega

lemma Safe.top (h : Safe P c w) (a b : ℕ) (j : Fin m) :
    (nodes (dim3 w a b c) w P j 2).val = Shell.blocks (P.pos j 2) w := by
  apply ZMod.val_natCast_of_lt
  change _ < (rect (full w a) (full w b) (cut w c) (cut w c) 2).val
  rw [LengthChange.count]
  have := h j 2
  omega

lemma Safe.margin (h : Safe P c w) (a b : ℕ) (j : Fin m) :
    LinkRP.margin (cut w c) 2 (nodes (dim3 w a b c) w P j) := by
  unfold LinkRP.margin
  rw [h.top]
  exact h j 2

#print axioms Room.mono
#print axioms Room.spin_room
#print axioms Valid.rooms
#print axioms Room.safe
#print axioms Safe.top
#print axioms Safe.margin

end YMCS.Marked.InfiniteBox
