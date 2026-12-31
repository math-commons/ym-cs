import ParityPhasePin
/-!
# Classical transfer of a site logarithm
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
open YMCS.Curvature.Block
open Torus.ParityClover.Bare
local notation "Roll" => YMCS.Curvature.Block.Route
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}
namespace Phase
open YMCS.SpatialCost
variable {d : Frame r X z} {x : Site d.grid} {f g : Field d.grid → ℂ} {b c : ℝ}
variable (v : Passage r X z ρ)
variable {y : Site (Cells.fine l v.w.M)} {F : Field (Cells.fine l v.w.M) → ℂ}

def push (F : Field (Cells.fine l v.w.M) → ℂ) := extendPatch p (F ∘ v.w.lift)

lemma Local.compatible (u : Local v.first y F b) : OnOrbits p (F ∘ v.w.lift) :=
  center_orbits (v.w.step v.d).move v.w.edge.center u.fixed

lemma Local.pushed (u : Local v.first y F b) :
    Local v.last (parent l v.w.M y) (push v F) (b/(l.val:ℝ)^4) := by
  refine ⟨extend_fixed (u.compatible v),?_⟩
  have k := (u.cost.advance v.w.edge).agree (g:=push v F) 0 (by
    intro U h
    rw [sub_zero]; exact extend_on (u.compatible v) h)
  constructor
  intro M T i a h
  have e : address v.w.M (pin (parent l v.w.M y)) 0 = address v.w.M (pin y) 0 := by
    rw [at_pin,← address_parent l _ (pin y),at_pin]
  erw [descend a _ _ e]
  exact k.read a h

lemma Local.pushed_at (u : Local v.first y F b) (V : Field v.w.M) (e : InPatch p V) :
    push v F V = F (v.w.E.center V) := by
  rw [push,extend_on (u.compatible v) e,Function.comp_apply]
  obtain ⟨w,h,rfl⟩ := e
  exact v.w.edge.center.read u.fixed h

def group (G : Site (Cells.fine l v.w.M) → Field (Cells.fine l v.w.M) → ℂ)
    (x : Site v.w.M) (U : Field v.w.M) :=
  ∑ y ∈ univ.filter (fun y => parent l v.w.M y = x), push v (G y) U

theorem grouped (G : Site (Cells.fine l v.w.M) → Field (Cells.fine l v.w.M) → ℂ)
    (m : 0 ≤ b) (u : ∀ y, Local v.first y (G y) b) (x : Site v.w.M) :
    Local v.last x (group v G x) (b / (l.val:ℝ)) := by
  let J := univ.filter (fun y => parent l v.w.M y = x)
  have e : (J.card:ℝ) ≤ (l.val:ℝ)^3 := by exact_mod_cast YMCS.Ward.Path.cube l x
  refine (Local.sum (d:=v.last) (x:=x) (F:=fun i => push v (G i)) (b:=b/(l.val:ℝ)^4) J ?_).relax ?_
  · intro y a
    have q := (u y).pushed v
    rw [(mem_filter.mp a).2] at q
    exact q
  · refine (mul_le_mul_of_nonneg_right e (by positivity)).trans ?_
    exact le_of_eq (by field_simp)

theorem group_at (G : Site (Cells.fine l v.w.M) → Field (Cells.fine l v.w.M) → ℂ)
    (u : ∀ y, Local v.first y (G y) b) (U : Field v.w.M) (e : InPatch p U) :
    ∑ x, group v G x U = ∑ y, G y (v.w.E.center U) := by
  unfold group
  rw [sum_fiberwise]
  exact sum_congr rfl fun i _ => (u i).pushed_at v U e

#print axioms Local.pushed
#print axioms Local.pushed_at
#print axioms grouped
#print axioms group_at
end Phase
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
