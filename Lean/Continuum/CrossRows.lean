import CrossReferenceMean

/-!
# Replication of a bank of parallel lines

Work in the cyclically permuted box, with direction 2 normal to the
plane. The original time ticks now run along direction 1. Replication
covers one translated collection of lines on each plane.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical ComplexOrder
namespace YMCS.Marked.XJ.Match.Cross.Gram.Board
open Torus Torus.Rigid Cyclic Stencil Replicas
open Shell Shell.LocalPhase Shell.Unpaired
open Torus.Bridge Torus.Vacuum
open Half Reversal Bridge.Plane LinkRP
open Refinement SiteRegularity CutSpectra
open Chart Ward Torus.Bridge.Strip
open YMCS.StripPrice YMCS.StripPrice.Cut

variable {N : Shape} {β : ℝ} {k : ℤ} {o : Mesh 1} {l : ℕ} {b : ℝ}
variable {s : Fin l → ℤ}

def rowPoint (N : Shape) (t : ℤ) : Site N := Pi.single 1 (t : ZMod (N 1).val)
def rowStart (N : Shape) (x : ZMod (N 0).val) : Site N := Pi.single 0 x

def inPlane (β : ℝ) (U : Field N) (i : ℤ) :=
  (Y β U (rowPoint N i) (Cyclic.diag 2)).re

lemma in_plane_cont (N : Shape) (β : ℝ) : Continuous (inPlane (N:=N) β) :=
  continuous_pi fun _ => Complex.continuous_re.comp (Y_continuous ..)

lemma row_point_rotate (N : Shape) (i : ℤ) :
    rowPoint (N ∘ cyc) i = rotateNode (clockStep N i) := by
  funext j
  fin_cases j
  · change rowPoint (N ∘ cyc) i 0 = clockStep N i 1
    simp [rowPoint,clockStep]
    rfl
  · change rowPoint (N ∘ cyc) i 1 = clockStep N i 2
    simp [rowPoint,clockStep]
    rfl
  · change rowPoint (N ∘ cyc) i 2 = clockStep N i 0
    simp [rowPoint,clockStep]
    rfl

lemma in_plane_rotate (β : ℝ) (U : Field N) : inPlane β (axisMap cyc U) = column β U := by
  funext i
  unfold inPlane
  rw [row_point_rotate]
  exact congrArg Complex.re (Y_rotate β U (clockStep N i) (Cyclic.diag 0))

lemma in_plane_read (N : Shape) (β : ℝ) (k : ℤ) {f : (ℤ → ℝ) → ℝ} (c : Continuous f) :
    readReal (N:=N ∘ cyc) β k (fun U => f (inPlane β U)) = columnRead N β k f := by
  have v : Continuous (fun U : Field (N ∘ cyc) => (f (inPlane β U) : ℂ)) :=
    Complex.continuous_ofReal.comp (c.comp (in_plane_cont _ _))
  unfold columnRead readReal
  rw [same_expectation (axis_law cyc) (fun U => density_cycle U β k) _ v]
  simp only [in_plane_rotate,Function.comp_apply]

def rowValue (β b : ℝ) (s : Fin l → ℤ) (U : Field N) :=
  |deviation b s (inPlane β U)|

lemma row_value_cont (N : Shape) (β b : ℝ) (s : Fin l → ℤ) :
    Continuous (rowValue (N:=N) β b s) :=
  ((deviation_cont b s).comp (in_plane_cont _ _)).abs

lemma row_value_read (N : Shape) (β b : ℝ) (s : Fin l → ℤ) :
    PlaneRead (rowValue (N:=N) β b s) := by
  intro U V h
  have e : inPlane β U = inPlane β V := by
    funext i
    exact congrArg Complex.re (diagonal_slice (x:=rowPoint N i) h
      (by simp [rowPoint]) β)
  rw [rowValue,rowValue,e]

lemma move_read {F : Field N → ℝ} (a : PlaneRead F) (v : Site N) (d : v 2 = 0) :
    PlaneRead (fun U => F (slide v U)) := by
  intro U V b
  apply a
  intro x h i q
  apply b _ _ i q
  change x 2 + v 2 = 0
  rw [d,h,add_zero]

def rows (β b t : ℝ) (s : Fin l → ℤ) (U : Field N) :=
  (t*l) * ∑ x : ZMod (N 0).val, rowValue β b s (slide (rowStart N x) U)

lemma rows_cont (N : Shape) (β b t : ℝ) (s : Fin l → ℤ) :
    Continuous (rows (N:=N) β b t s) :=
  continuous_const.mul (continuous_finsetSum _ fun _ _ =>
    (row_value_cont _ _ _ _).comp (continuous_pi fun _ => continuous_apply _))

lemma rows_read (N : Shape) (β b t : ℝ) (s : Fin l → ℤ) :
    PlaneRead (rows (N:=N) β b t s) := by
  intro U V h
  unfold rows
  apply congrArg (fun r : ℝ => (t*l) * r)
  refine sum_congr rfl fun x _ => ?_
  exact move_read (row_value_read N β b s) (rowStart N x) (by simp [rowStart]) U V h

lemma rows_mean (N : Shape) (β : ℝ) (k : ℤ) (b t : ℝ) (s : Fin l → ℤ) :
    readReal (N:=N) β k (rows β b t s) =
      (t*l) * (((N 0).val:ℝ) * readReal (N:=N) β k (rowValue β b s)) := by
  let A := fun x (U : Field N) => rowValue β b s (slide (rowStart N x) U)
  have c (x) : Continuous (A x) := (row_value_cont _ _ _ _).comp
    (continuous_pi fun _ => continuous_apply _)
  unfold rows
  rw [real_mul,real_sum _ _ c]
  have r (x) : readReal β k (A x) = readReal (N:=N) β k (rowValue β b s) :=
    real_slide _ _ (row_value_cont _ _ _ _) _
  simp only [r,sum_const,card_univ,ZMod.card,nsmul_eq_mul]

def rowCount (o : Mesh 1) (l : ℕ) :=
  ((o.sides 0).val:ℝ) * (o.sides 1).val * l

def ratioBill (k : ℤ) (o : Mesh 1) :=
  partitionRatioSq (o.sides ∘ cyc) (beta 1 o.a) k

def sourceBill (o : Mesh 1) (s : Fin l → ℤ) (b t : ℝ) :=
  wilsonTilt (N:=o.sides ∘ cyc) (beta 1 o.a) (planeSum (rows (beta 1 o.a) b t s))

theorem row_bill (k : ℤ) (h : 4 ≤ (o.sides 0).val) (s : Fin l → ℤ) (b t : ℝ) :
    Real.exp (2 * t * rowCount o l * centerCost k o s b) ≤
      ratioBill k o * sourceBill o s b t := by
  let N := o.sides ∘ cyc
  have a := plane_wilson (N:=N) (beta_pos o).le k h
    (rows_cont N (beta 1 o.a) b t s) (rows_read N _ b t s)
  rw [rows_mean] at a
  have z : readReal (N:=N) (beta 1 o.a) k (rowValue (beta 1 o.a) b s) = centerCost k o s b :=
    in_plane_read (f:=fun z => |deviation b s z|) o.sides _ _ (deviation_cont ..).abs
  rw [z] at a
  refine le_trans (le_of_eq ?_) a
  change Real.exp (2*t*rowCount o l*centerCost k o s b) =
    Real.exp (2*((o.sides 0).val:ℝ)*(t*l*(((o.sides 1).val:ℝ)*centerCost k o s b)))
  rw [rowCount]
  congr 1
  ring

end YMCS.Marked.XJ.Match.Cross.Gram.Board
