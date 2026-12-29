import CylinderRaw

/-!
# The rounded insertions agree in the short and long time strips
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

def Fits (P : Plan m) (n : ℕ) := ∀ j, 0 < P.pos j 2 ∧ P.pos j 2 < (n:ℝ)/3

lemma Forward.fits (h : Forward X Y P) : ∀ᶠ n in atTop, Fits P n := by
  exact eventually_all.mpr fun j =>
    (((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const (show (0:ℝ)<3 by norm_num)).eventually
      (eventually_gt_atTop (P.pos j 2))).mono fun _ e => ⟨h.2 _,e⟩

lemma Fits.margin (h : Fits P n) (q : 0 < n) (A B : Beam) :
    ∀ᶠ w in BoxControl.fine, ∀ j,
      margin (cut w n) 2 (lattice (box A B (arm q) w) (round P) w j) :=
  eventually_all.mpr fun j => margin_time (P:=P) q j (h j).1 (h j).2

lemma time_val (q : 0 < n) (j : Fin m) (x : 0 < P.pos j 2)
    (y : P.pos j 2 < (n:ℝ)/3) :
    ∀ᶠ w in BoxControl.fine, ∀ a b s, cut w n ≤ s →
      ((lattice (rect a b (cut w n) s) (round P) w j 2).val : ℤ) = round P w j 2 := by
  have v := round_tracks P j 2
  have u := (Orbit.ticks_limit BoxControl.shrinks (by norm_num : (0:ℝ)<1/3)).mul_const (n:ℝ)
  filter_upwards [v.eventually (lt_mem_nhds x),v.eventually_lt u (by linarith)] with w a b
  intro c d s p
  let z := round P w j 2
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

lemma Fits.align (h : Fits P n) (q : 0 < n) (A B : Beam) (u : ℝ) :
    ∀ᶠ w in BoxControl.fine, ∀ j, LengthChange.Match
      (lattice (box A B (arm q) w) (round P) w j)
      (lattice (rect (A.len w) (B.len w) (cut w n) (outer n u w)) (round P) w j) := by
  apply eventually_all.mpr
  intro j
  filter_upwards [time_val (P:=P) q j (h j).1 (h j).2] with w e
  refine ⟨rfl,rfl,Int.ofNat_inj.mp ?_⟩
  exact (e (A.len w) (B.len w) _ le_rfl).trans
    (e _ _ _ (show cut w n ≤ outer n u w by unfold outer tag;omega)).symm

#print axioms Forward.fits
#print axioms Fits.margin
#print axioms time_val
#print axioms Fits.align

end YMCS.Marked.InfiniteBox.Cylinder
