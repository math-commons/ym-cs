import BoxPositiveForm

/-!
# Reflection positivity on a common form for all separated positive-time words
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
variable {L : Period} {F : Fin n → Vertex × Fin m}
open ThermalBound (Scalar)
open Five.Exterior
variable {μ C : ℝ}
variable {G : Mesh 1 → Mesh 1}
variable {X : Coordinates m}
variable {D : Plan n} {Y : Coordinates n}
variable {ι : Type} [Fintype ι] {s : ι → ℕ}

def grid (q : 0 < n) := rectangle (arm q) (arm q) (arm q)

lemma margin_time (q : 0 < n) (j : Fin m) (x : 0 < P.pos j 2)
    (y : P.pos j 2 < (n:ℝ)/3) :
    ∀ᶠ w in BoxControl.fine, margin (cut w n) 2 (lattice (grid q w).sides (round P) w j) := by
  have v := round_tracks P j 2
  have u := (Orbit.ticks_limit BoxControl.shrinks (by norm_num : (0:ℝ)<1/3)).mul_const (n:ℝ)
  have d := v.add (BoxControl.shrinks.mul_const 3)
  rw [zero_mul,add_zero] at d
  have t := BoxControl.shrinks.mul_const 1
  rw [zero_mul] at t
  filter_upwards [t.eventually_lt v x,d.eventually_lt u (by linarith)] with w a b
  let z := round P w j 2
  change w.a * 1 < w.a * (z:ℝ) at a
  change w.a * (z:ℝ) + w.a * 3 < w.a * (unit w:ℝ) * n at b
  have i : 1 < z := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp a
  rw [← mul_add,mul_assoc] at b
  have f : z + 3 < (unit w:ℤ)*n := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp b
  have e : ((grid q w).sides 2).val = cut w n + 1 + cut w n + 1 :=
    LengthChange.count (full w n) (full w n) _ _
  have g := ZMod.val_intCast (n:=((grid q w).sides 2).val) z
  have h : (unit w:ℤ)*n = (cut w n:ℤ)+1 := by exact_mod_cast (BoxControl.cut_eq w q).symm
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at g
  change 2 ≤ (z : ZMod ((grid q w).sides 2).val).val ∧
    (z : ZMod ((grid q w).sides 2).val).val+2 < cut w n
  omega

def gram (l : ℕ) (P : Plan m) (D : Plan n) := sign D * plane l (pair P D)

lemma finite_form (l : ℕ) (W : ∀ i, Plan (s i)) (p : ∀ i, Upper (W i)) :
    ∀ᶠ n : ℕ in atTop,
      formPositive (fun i j => sign (W j) * view l (pair (W i) (W j)) n n n) := by
  haveI := BoxControl.fine_live
  have u : ∀ᶠ n : ℕ in atTop, ∀ i j, (W i).pos j 2 < (n:ℝ)/3 :=
    eventually_all.mpr fun i => eventually_all.mpr fun j =>
      ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_div_const
        (show (0:ℝ)<3 by norm_num)).eventually (eventually_gt_atTop _)
  have v := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    large_clear (pair_inj (p i) (p j))
  filter_upwards [u,v,eventually_gt_atTop 0] with n b a q
  refine positive_limit (A:=fun w i j => matrixEntry (grid q) l w (W i) (W j))
    (F:=BoxControl.fine) ?_ (fun i j => ?_)
  · have e := eventually_all.mpr fun i => eventually_all.mpr fun j =>
      margin_time (P:=W i) q j ((p i).2 j) (b i j)
    exact e.mono fun w h => matrix_positive _ _ _ (LengthChange.count
      (full w n) (full w n) (cut w n) (cut w n)) W h
  exact (placed_limit l (a i j) (G:=grid q) (rect_limit _ _ _ BoxControl.shrinks)
    (fun _ => rfl) (fun _ => rfl) (tracks_pair (round_tracks _) (round_tracks _))).const_mul _

theorem reflection_positive (z : Scalar l r) (W : ∀ i, Plan (s i)) (p : ∀ i, Upper (W i)) :
    formPositive (fun i j => gram l (W i) (W j)) :=
  positive_limit (A:=fun n i j => sign (W j) * view l (pair (W i) (W j)) n n n)
    (finite_form l W p) (fun i j => (cube_limit z (pair_inj (p i) (p j))).const_mul _)

#print axioms margin_time
#print axioms finite_form
#print axioms reflection_positive

end YMCS.Marked.InfiniteBox
