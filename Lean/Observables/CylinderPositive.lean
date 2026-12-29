import CylinderInside

/-!
# Reflection positivity on the whole cylinder for products of different lengths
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
open Five.Exterior.LimitRank (Z)
variable {z : ℝ}
variable {ι : Type} [Fintype ι] {s₀ : ι → ℕ} {R q : ℝ}
variable {S : Base} {t₀ t₁ b₀ R₀ : ℝ}

def gram (S : Base) (l : ℕ) (P : Plan m) (D : Plan n) :=
  sign D * limit l S.x S.y (pair P D)

theorem fixed_form (l : ℕ) (q : 0 < R) (W : ∀ i, Plan (s₀ i)) (p : ∀ i, Within S (W i) R) :
    formPositive (fun i j => sign (W j) * physical l (pair (W i) (W j)) (S.period R)) := by
  haveI := BoxControl.fine_live
  let A := spatial S.px
  let B := spatial S.py
  let D := spatial (mul_pos two_pos q)
  let G := rectangle D A B
  have v : Tendsto G BoxControl.fine (approach thermalNode (S.period R)) :=
    rect_limit D A B BoxControl.shrinks
  refine positive_limit (A:=fun w i j => matrixEntry G l w (W i) (W j))
    (F:=BoxControl.fine) ?_ (fun i j => ?_)
  · have e : ∀ᶠ w in BoxControl.fine, ∀ i j, margin (LengthChange.cut (2*R) w.a)
        2 (lattice (G w).sides (round (W i)) w j) :=
      eventually_all.mpr fun i => eventually_all.mpr fun j =>
        margin_R (P:=W i) (mul_pos two_pos q) j ((p i).2.1.2 j) ((p i).2.2 j)
    exact e.mono fun w h => matrix_positive _ _ _
      (LengthChange.count (A.len w) (B.len w) (LengthChange.cut (2*R) w.a)
        (LengthChange.cut (2*R) w.a)) W h
  exact (placed_limit l ((p i).clear (p j)) v (fun _ => rfl) (fun _ => rfl)
    (tracks_pair (round_tracks _) (round_tracks _))).const_mul _

theorem positive (l : ℕ) (W : ∀ i, Plan (s₀ i)) (p : ∀ i, Forward S.x S.y (W i)) :
    formPositive (fun i j => gram S l (W i) (W j)) := by
  have e : ∀ᶠ R : ℝ in atTop, ∀ i j, (W i).pos j 2 < R :=
    eventually_all.mpr fun _ => eventually_all.mpr fun _ => eventually_gt_atTop _
  refine positive_limit (A:=fun R i j => sign (W j) * physical l
    (pair (W i) (W j)) (S.period R)) (F:=atTop) ?_ ?_
  · filter_upwards [e,eventually_gt_atTop 0] with R h r
    exact fixed_form l r W (fun i => ⟨r,p i,h i⟩)
  exact fun i j => ((tends l S.px S.py ((p i).pair (p j))).comp
    (tendsto_id.const_mul_atTop two_pos)).const_mul _

#print axioms fixed_form
#print axioms positive

end YMCS.Marked.InfiniteBox.Cylinder
