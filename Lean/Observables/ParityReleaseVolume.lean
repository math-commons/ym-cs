import ParitySchurSite
/-!
# Physical volume per frame and summable inverse-temperature scales
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.XJ.Match.Compatible
open Torus Torus.Vacuum Torus.Cells Torus.Vacuum.Slice
open Torus.Vacuum.Slice.Continuation Torus.Vacuum.Comparison
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial
open YMCS.Torus.Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open YMCS.MarkedIntegral (Bounded)
open YMCS.Ward.Path YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation
open YMCS.HighForm.Series Real
open YMCS.SignedCover.TiltDisk

namespace Carry
variable {l : ℕ+} {τ : ℝ} {p : Setup l τ 1}
open Cluster PairStep PairStep.Inherited YMCS.Curvature.Scales
variable {r : Rule p} {X : Locations 2} {z ρ : ℝ} {initial : Frame r X z → Prop}
  {P : Controls} {s : Sample} {h : History 1 P z s}
open YMCS.Curvature.Block YMCS.Curvature.Block.Matching
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
namespace Linked
variable (t : Linked r X ρ initial h)

theorem scale_cascade : Cascade (h.n+1) (fun j => (t.frame j).scale) := by
  have good (j : ℕ) (b : j ≤ h.n+1) : 0 ≤ (t.frame j).scale := by
    rw [t.scale j b, t.output]
    have ht := t.after (Fin.last h.n)
    rw [← ht]
    exact mul_nonneg (by positivity) (t.edge (Fin.last h.n)).w.fp.le
  refine ⟨good,fun j hj => ?_⟩
  apply le_trans _ (t.ratio ⟨j,hj⟩).symm.le
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast r.block) (good (j+1) hj)

lemma lengths (i : Fin (h.n+1)) (c : Axis) :
    (((t.frame i).grid c).val:ℝ) =
      (l.val:ℝ)*(((t.frame (i.val+1)).grid c).val:ℝ) := by
  rw [← t.before i,← t.after i]
  change ((l.val * ((t.edge i).w.M c).val : ℕ) : ℝ) = _
  rw [Nat.cast_mul]
  rfl

theorem lengths_scale {B : ℝ} (c : Axis)
    (e : (((t.frame 0).grid c).val:ℝ) = B * (t.frame 0).scale)
    (j : ℕ) (hj : j ≤ h.n+1) :
    (((t.frame j).grid c).val:ℝ) = B * (t.frame j).scale := by
  induction j with
  | zero => exact e
  | succ j ih =>
    have a := ih (by omega)
    let i : Fin (h.n+1) := ⟨j,hj⟩
    rw [show (((t.frame j).grid c).val:ℝ) = _ from t.lengths i c,
      show (t.frame j).scale = _ from t.ratio i,mul_left_comm B] at a
    exact mul_left_cancel₀ (by positivity : (l.val:ℝ) ≠ 0) a

lemma frame_β (i : Fin (h.n+1)) : (t.system i).β = (t.frame i).scale := by
  rw [← t.before i]
  rfl

theorem owner_count {B : ℝ}
    (e : ∀ c : Axis, (((t.frame 0).grid c).val:ℝ) = B * (t.frame 0).scale)
    (i : Fin (h.n+1)) :
    owners (t.system i) ≤ (3*B^3)*(t.frame i).scale^3 := by
  let Q := t.system i
  have b : Fintype.card (Free Q.l Q.M) ≤ Fintype.card (Slice.Edge Q.l Q.M) :=
    Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  change _ ≤ Fintype.card (Site (t.edge i).first.grid × Axis) at b
  rw [t.before i,Fintype.card_prod] at b
  have count₁ (N : Shape) : Fintype.card (Site N) = ∏ c, (N c).val := by
    simp only [Site,Fintype.card_pi,ZMod.card]
  rw [count₁] at b
  have o := Nat.cast_le (α:=ℝ) |>.mpr b
  refine o.trans_eq ?_
  simp only [Nat.cast_mul,Nat.cast_prod,fun c => t.lengths_scale c (e c) i i.isLt.le,
    Finset.prod_const,card_univ,Axis,Fintype.card_fin,Nat.cast_ofNat]
  ring

#print axioms scale_cascade
#print axioms lengths_scale
#print axioms owner_count
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
