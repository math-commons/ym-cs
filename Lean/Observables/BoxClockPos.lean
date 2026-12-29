import BoxClockRange

/-!
# Positivity at each real cube inside the positive-time window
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
open scoped InnerProductSpace
open UniformSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {t₀ t₁ b₀ R₀ : ℝ}

def realGrid (q : 0 < 2*R₀) :=
  let a := LengthChange.regular (D:=id) BoxControl.shrinks q
  rectangle a a a

lemma margin_R (q : 0 < 2*R₀) (j : Fin m) (x : 0 < P.pos j 2)
    (y : P.pos j 2 < R₀) :
    ∀ᶠ w in BoxControl.fine, margin (LengthChange.cut (2*R₀) w.a) 2 (lattice (realGrid q w).sides (round P) w j) := by
  have v := round_tracks P j 2
  have u := Shell.block_length (r:=id) BoxControl.shrinks (show 0 < 2*R₀/2 by linarith)
  have d := v.add (BoxControl.shrinks.mul_const 3)
  rw [zero_mul,add_zero] at d
  have t := BoxControl.shrinks.mul_const 1
  rw [zero_mul] at t
  filter_upwards [t.eventually_lt v x,d.eventually_lt u (by linarith)] with w a b
  let z := round P w j 2
  change w.a * 1 < w.a * (z:ℝ) at a
  change w.a * (z:ℝ) + w.a * 3 < w.a * (Shell.blocks (2*R₀/2) w:ℝ) at b
  have i : 1 < z := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp a
  rw [← mul_add] at b
  have f : z + 3 < (Shell.blocks (2*R₀/2) w:ℤ) := by exact_mod_cast (mul_lt_mul_iff_right₀ w.pos).mp b
  have e : ((realGrid q w).sides 2).val = LengthChange.cut (2*R₀) w.a + 1 + LengthChange.cut (2*R₀) w.a + 1 :=
    LengthChange.count (LengthChange.slots (2*R₀) w.a) (LengthChange.slots (2*R₀) w.a)
      (LengthChange.cut (2*R₀) w.a) (LengthChange.cut (2*R₀) w.a)
  have g := ZMod.val_intCast (n:=((realGrid q w).sides 2).val) z
  have h : (Shell.blocks (2*R₀/2) w:ℤ) = (LengthChange.cut (2*R₀) w.a:ℤ)+1 := by simp [Shell.blocks,LengthChange.cut]
  rw [Int.emod_eq_of_lt (by omega) (by omega)] at g
  change 2 ≤ (z : ZMod ((realGrid q w).sides 2).val).val ∧
    (z : ZMod ((realGrid q w).sides 2).val).val+2 < LengthChange.cut (2*R₀) w.a
  omega


theorem real_form (l : ℕ) (q : 0 < 2*R₀)
    (W : ι → Plan m) (p : ∀ i, Fits (W i) R₀) :
    formPositive (fun i j => sign (W j) * physical l (pair (W i) (W j)) (sides R₀)) := by
  haveI := BoxControl.fine_live
  let A := LengthChange.regular (D:=id) BoxControl.shrinks q
  have v : Tendsto (realGrid q) BoxControl.fine (approach thermalNode (sides R₀)) := by
    have e : rect_size A A A = sides R₀ := by funext i;fin_cases i <;> rfl
    rw [← e]
    exact rect_limit _ _ _ BoxControl.shrinks
  refine positive_limit (A:=fun w i j => matrixEntry (realGrid q) l w (W i) (W j))
    (F:=BoxControl.fine) ?_ (fun i j => ?_)
  · have e := eventually_all.mpr fun i => eventually_all.mpr fun j =>
      margin_R (P:=W i) q j ((p i).2.1.2 j) (abs_lt.mp ((p i).2.2 j 2)).2
    exact e.mono fun w h => matrix_positive _ _ _
      (LengthChange.count (A.len w) (A.len w)
        (LengthChange.cut (2*R₀) w.a) (LengthChange.cut (2*R₀) w.a)) W h
  exact (placed_limit l ((p i).clear (p j)) v (fun _ => rfl) (fun _ => rfl)
    (tracks_pair (round_tracks _) (round_tracks _))).const_mul _

#print axioms margin_R
#print axioms real_form

end YMCS.Marked.InfiniteBox
