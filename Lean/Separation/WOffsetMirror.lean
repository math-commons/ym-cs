import WindowIdentify
import LoopTimeTileNear
import WilsonPlaceBase
import LoopTimeChargeAxes
/-! Reflection of a square with one axis normal to a site cut. -/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate ComplexOrder
namespace YMCS.Torus.WilsonLoop.Time.Separation
open LatticePaths Vacuum Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut YMCS.Marked
open Marked.Ball.Selection Marked.Ball.Slot.PairSum
open Profile
variable {N : Shape} {β : ℝ} {k r n a b : ℕ}

open Tile
variable {j : Axis} (e : (N 2).val = endIndex n + 1)

lemma reflected_height (x : Site N) :
    (origin e).image x 2 = - x 2 := by
  change (origin e).image x (origin e).axis = _
  rw [Cut.image_same]
  change (0:Stamp N)+0-x 2 = _
  simp

lemma transverse (x : Site N) (h : j ≠ 2) :
    (origin e).image x j = x j :=
  Cut.image_ne _ _ h

lemma last_link (U : Field N) (x : Site N) (a : ℕ) :
    run 2 U x (a+1) = run 2 U x a * U (reach 2 x a, 2) := by
  induction a generalizing x with
  | zero => rw [Tile.succ,run_zero,run_zero,reach_zero,mul_one,one_mul]
  | succ a ih => rw [Tile.succ,ih,Tile.succ 2 U x a,Tile.plus,mul_assoc]

lemma normal_end (x : Site N) (a : ℕ) :
    (origin e).image (reach 2 x a) = (origin e).image x - a • Pi.single 2 1 := by
  induction a generalizing x with
  | zero => simp [reach_zero]
  | succ a ih => rw [Tile.plus,ih,Mixed.back_address,succ_nsmul]; abel

lemma normal_run (U : Field N) (x : Site N) (a : ℕ) :
    run 2 ((origin e).mirror U) x a =
      (run 2 U ((origin e).image (reach 2 x a)) a)⁻¹ := by
  induction a generalizing x with
  | zero => rw [run_zero,run_zero,inv_one]
  | succ a ih =>
    rw [Tile.succ,ih,Mixed.time_eq,Tile.plus,last_link,_root_.mul_inv_rev]
    rw [normal_end]
    have h : reach 2 ((origin e).image (Torus.step x 2) - a • Pi.single 2 1) a =
        (origin e).image x - Pi.single 2 1 := by
      rw [Tile.reach,sub_add_cancel,Mixed.back_address]
    rw [h]

lemma folded_square (j : Axis) (p : j ≠ 2) (U : Field N) (x : Site N) (a : ℕ) :
    (rectangle x 2 j a a).value ((origin e).mirror U) =
      (rectangle ((origin e).image (reach 2 x a)) 2 j a a).value U := by
  let c := origin e
  let y := c.image (reach 2 x a)
  have back : reach 2 y a = c.image x := by
    exact show reach 2 ((origin e).image (reach 2 x a)) a = (origin e).image x by
      rw [normal_end,reach,sub_add_cancel]
  have conjg : (rectangle x 2 j a a).hol (c.mirror U) =
      (run 2 U y a)⁻¹ * ((rectangle y 2 j a a).hol U)⁻¹ * run 2 U y a := by
    have pj : j ≠ c.axis := p
    rw [Tile.rect,Tile.rect,Tile.mirror_run c pj,Tile.mirror_run c pj,
      normal_run e,normal_run e,Tile.commute 2 j,Tile.mirror_end c pj,back]
    change (run 2 U y a)⁻¹ * run j U y a * ((run 2 U (reach j y a) a)⁻¹)⁻¹ *
        (run j U (c.image x) a)⁻¹ = _
    group
  change (rectangle x 2 j a a).value (c.mirror U) = (rectangle y 2 j a a).value U
  rw [Contour.value,conjg,Contour.value]
  have trace (A B : SU) : (A⁻¹ * B⁻¹ * A).val.trace = B.val.trace := by
    have h := conjugated_trace A⁻¹ (B⁻¹).val
    rw [inv_inv] at h
    exact h.trans (by change B.valᴴ.trace = _; rw [trace_conjTranspose,real_trace])
  rw [trace]

#print axioms folded_square

end YMCS.Torus.WilsonLoop.Time.Separation
