import CrossPlane

/-!
# A positive real functional on the entire 00 line

All the spatial leaves of the 22 clover belong to a single plane.
A cyclic change of variables carries the result to a column of 00
clovers at arbitrary times.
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

variable {N : Shape} {β : ℝ} {k : ℤ} {A B m l : ℕ}
variable {F : Field N → ℝ}

def SameSlice (U V : Field N) :=
  ∀ x : Site N, x 2 = 0 → ∀ i : Axis, i ≠ 2 → U (x,i) = V (x,i)

variable {U V : Field N} {x : Site N} {i j : Axis}

lemma back_spatial (hx : x 2 = 0) (hi : i ≠ 2) (s : Bool) :
    back x i s 2 = 0 := by
  cases s <;> simp [back,hx,Pi.single_eq_of_ne (Ne.symm hi)]

lemma step_spatial (hx : x 2 = 0) (hi : i ≠ 2) : Torus.step x i 2 = 0 := by
  simp [Torus.step,hx,Pi.single_eq_of_ne (Ne.symm hi)]

lemma path_slice (a : SameSlice U V) (hx : x 2 = 0) (hi : i ≠ 2) (s : Bool) :
    Torus.path U x i s = Torus.path V x i s := by
  rw [Torus.path,Torus.path,a _ (back_spatial hx hi s) _ hi]

lemma face_slice (a : SameSlice U V) (hx : x 2 = 0) (hi : i ≠ 2) (hj : j ≠ 2) :
    Torus.face U x i j = Torus.face V x i j := by
  rw [Torus.face,Torus.face,a _ hx _ hi,a _ hx _ hj,
    a _ (step_spatial hx hi) _ hj,a _ (step_spatial hx hj) _ hi]

lemma leaf_slice (a : SameSlice U V) (hx : x 2 = 0) (hi : i ≠ 2) (hj : j ≠ 2)
    (s t : Bool) : Torus.leaf U x i j s t = Torus.leaf V x i j s t := by
  have b := back_spatial hx hj t
  simp only [Torus.leaf,path_slice a hx hj t,path_slice a b hi s,
    face_slice a (back_spatial b hi s) hi hj]

lemma diagonal_slice (a : SameSlice U V) (hx : x 2 = 0) (β : ℝ) :
    Y β U x (Cyclic.diag 2) = Y β V x (Cyclic.diag 2) := by
  have w : clover U x 2 = clover V x 2 := by
    simp only [clover,leaf_slice a hx (by decide : (2:Axis)+1 ≠ 2)
      (by decide : (2:Axis)+2 ≠ 2)]
  simp only [Y,Cyclic.diag,w]

def column (β : ℝ) (U : Field N) (t : ℤ) :=
  (Y β U (clockStep N t) (Cyclic.diag 0)).re

lemma column_cont (N : Shape) (β : ℝ) : Continuous (column (N:=N) β) :=
  continuous_pi fun _ => Complex.continuous_re.comp (Y_continuous ..)

def columnRead (N : Shape) (β : ℝ) (k : ℤ) (f : (ℤ → ℝ) → ℝ) :=
  readReal (N:=N) β k (f ∘ column β)

theorem column_positive (g : 0 ≤ β) (k : ℤ) (h : 4 ≤ (N 0).val)
    {f : (ℤ → ℝ) → ℝ} (c : Continuous f) (p : ∀ z, 0 ≤ f z) :
    0 ≤ columnRead N β k f := by
  let y := fun t => rotateNode (clockStep N t)
  let W := fun (U : Field (N ∘ cyc)) (t : ℤ) =>
    (Y β U (y t) (backLabel (Cyclic.diag 0))).re
  have t : Continuous W := continuous_pi fun _ =>
    Complex.continuous_re.comp (Y_continuous ..)
  have s : PlaneRead (f ∘ W) := by
    intro U V a
    apply congrArg f
    funext i
    have b : y i 2 = 0 := Pi.single_eq_of_ne (show (0:Axis) ≠ 2 by decide) (i : ZMod (N 2).val)
    exact congrArg Complex.re (diagonal_slice a b β)
  have r := plane_positive g k (N:=N ∘ cyc) h (c.comp t) s (fun _ => p _)
  have e : readReal β k (f ∘ W) = columnRead N β k f := by
    have z (U : Field N) : W (axisMap cyc U) = column β U := by
      funext i
      exact congrArg Complex.re (Y_rotate β U _ _)
    have d := same_expectation (axis_law cyc) (fun U => density_cycle U β k) _
      (Complex.continuous_ofReal.comp (c.comp t))
    rw [columnRead,readReal,readReal]
    apply congrArg Complex.re
    refine d.trans ?_
    simp only [Function.comp_apply,z]
  rwa [e] at r

open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson.Dispersion.Twist

variable {f g : (ℤ → ℝ) → ℝ}

lemma column_integral (N : Shape) (β : ℝ) (k : ℤ) (a : Continuous f) :
    columnRead N β k f =
      ∫ U, f (column β U) * Block.rho β k U ∂prior N :=
  read_real_eq β k (a.comp (column_cont _ _))

lemma column_sub (N : Shape) (β : ℝ) (k : ℤ) (a : Continuous f) (b : Continuous g) :
    columnRead N β k (fun x => f x - g x) = columnRead N β k f - columnRead N β k g := by
  rw [column_integral (f:=fun x => f x - g x) _ _ _ (a.sub b),column_integral _ _ _ a,column_integral _ _ _ b]
  simp only [sub_mul]
  apply integral_sub
  · exact ((a.comp (column_cont _ _)).mul (Block.rho_cont _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  · exact ((b.comp (column_cont _ _)).mul (Block.rho_cont _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

lemma column_add (N : Shape) (β : ℝ) (k : ℤ) (a : Continuous f) (b : Continuous g) :
    columnRead N β k (fun x => f x + g x) = columnRead N β k f + columnRead N β k g := by
  have h := column_sub (f:=fun x => f x + g x) N β k (a.add b) b
  simp only [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

lemma column_mul (N : Shape) (β : ℝ) (k : ℤ) (t : ℝ) (a : Continuous f) :
    columnRead N β k (fun x => t * f x) = t * columnRead N β k f := by
  rw [column_integral (f:=fun x => t * f x) _ _ _ (continuous_const.mul a),column_integral _ _ _ a]
  simp only [mul_assoc,integral_const_mul]

lemma column_sum (N : Shape) (β : ℝ) (k : ℤ) {G : Fin l → (ℤ → ℝ) → ℝ}
    (a : ∀ i, Continuous (G i)) :
    columnRead N β k (fun x => ∑ i, G i x) = ∑ i, columnRead N β k (G i) := by
  rw [column_integral _ _ _ (continuous_finsetSum _ fun i _ => a i)]
  simp only [sum_mul]
  refine (integral_finsetSum _ ?_).trans (sum_congr rfl fun i _ =>
    (column_integral _ _ _ (a i)).symm)
  exact fun i _ =>
    (((a i).comp (column_cont _ _)).mul (Block.rho_cont _ _ _)).integrable_of_hasCompactSupport
      (.of_compactSpace _)

theorem column_mono (d : 0 ≤ β) (k : ℤ) (h : 4 ≤ (N 0).val) (a : Continuous f)
    (b : Continuous g) (p : ∀ z, f z ≤ g z) :
    columnRead N β k f ≤ columnRead N β k g := by
  have e := column_positive (f:=fun x => g x - f x) d k h (b.sub a) (fun z => sub_nonneg.mpr (p z))
  rwa [column_sub _ _ _ b a,sub_nonneg] at e

end YMCS.Marked.XJ.Match.Cross.Gram.Board
