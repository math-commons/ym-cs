import RegulatedAnchor

/-!
# Integer lifts approaching arbitrary separated positions stay inside the short slab
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Real
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.InfiniteBox.Cylinder
open Torus Torus.Rigid Torus.Bridge Cyclic
open Half Reversal Bridge.Plane LinkRP
open XJ XJ.Match XJ.Match.Cross.Gram.Board
open LengthChange (Port rect test count side mass square change)
open XJ.Match.Cross.Gram Shell.Unpaired
open Chart (dim)
open Padding
open BoxControl (full unit cut fine arm band length)
open Torus.ShortTrace Torus.ObservationGrid Five.Exterior
variable {N : Shape} {a b c d r s t l n m : ℕ} {H K : ℝ}
  {w : Mesh 1} {p : Fin m → Label} {x : Fin m → Site N}
  {P : Plan m} {D : Plan n} {L : Period} {G : Mesh 1 → Mesh 1}
  {X Y T U V μ C u v : ℝ} {A B : Beam} {Z₀ : Period → ℝ} {W : ℕ → ℝ} {f : ℝ → ℝ}
open Five.Exterior.Slab.AlongTime (residual residual_anti residual_nn)
variable {β ε δ z : ℝ} {sp : Spectrum (Stress.rect Z₀)}
variable {N₀ : Mesh 1 → ℕ} {Y₀ : ℕ → ℝ}
variable {J : Coordinates m}

lemma tracked_margin (k : Tracks P J) (q : 0 < n) (j : Fin m) (x : 0 < P.pos j 2)
    (y : P.pos j 2 < (n:ℝ)/3) :
    ∀ᶠ w in BoxControl.fine, margin (cut w n) 2 (lattice (grid q w).sides J w j) := by
  have v := k j 2
  have u := (Orbit.ticks_limit BoxControl.shrinks (by norm_num : (0:ℝ)<1/3)).mul_const (n:ℝ)
  have d := v.add (BoxControl.shrinks.mul_const 3)
  rw [zero_mul,add_zero] at d
  have t := BoxControl.shrinks.mul_const 1
  rw [zero_mul] at t
  filter_upwards [t.eventually_lt v x,d.eventually_lt u (by linarith)] with w a b
  let z := J w j 2
  change w.a * 1 < w.a * (z:ℝ) at a
  change w.a * (z:ℝ) + w.a * 3 < w.a * (unit w:ℝ) * n at b
  have i : 1 < z := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp a
  rw [← mul_add,mul_assoc] at b
  have f : z + 3 < (unit w:ℤ)*n := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp b
  have e : ((grid q w).sides 2).val = cut w n + 1 + cut w n + 1 :=
    LengthChange.count (BoxControl.full w n) (BoxControl.full w n) _ _
  have g := ZMod.val_intCast (n:=((grid q w).sides 2).val) z
  have h : (unit w:ℤ)*n = (cut w n:ℤ)+1 := by exact_mod_cast (BoxControl.cut_eq w q).symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at g
  change 2 ≤ (z : ZMod ((grid q w).sides 2).val).val ∧
    (z : ZMod ((grid q w).sides 2).val).val+2 < cut w n
  omega

lemma tracked_time (k : Tracks P J) (q : 0 < n) (j : Fin m) (x : 0 < P.pos j 2)
    (y : P.pos j 2 < (n:ℝ)/3) :
    ∀ᶠ w in BoxControl.fine, ∀ a b s, cut w n ≤ s →
      ((lattice (rect a b (cut w n) s) J w j 2).val : ℤ) = J w j 2 := by
  have v := k j 2
  have u := (Orbit.ticks_limit BoxControl.shrinks (by norm_num : (0:ℝ)<1/3)).mul_const (n:ℝ)
  filter_upwards [v.eventually (lt_mem_nhds x),v.eventually_lt u (by linarith)] with w a b
  intro c d s p
  let z := J w j 2
  change 0 < w.a * (z:ℝ) at a
  change w.a * (z:ℝ) < w.a * (unit w:ℝ) * n at b
  have i : 0 < z := by exact_mod_cast pos_of_mul_pos_right a w.pos.le
  rw [mul_assoc] at b
  have f : z < (unit w:ℤ)*n := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp b
  have e := LengthChange.count c d (cut w n) s
  have g := ZMod.val_intCast (n:=((rect c d (cut w n) s) 2).val) z
  have h : (unit w:ℤ)*n = (cut w n:ℤ)+1 := by exact_mod_cast (BoxControl.cut_eq w q).symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at g
  exact g

#print axioms tracked_margin
#print axioms tracked_time

end YMCS.Marked.InfiniteBox.Cylinder
