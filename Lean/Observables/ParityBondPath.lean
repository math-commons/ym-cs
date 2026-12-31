import ParityBondMove
/-!
# Testing a retained coefficient by the unique chain of linear lifts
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
open Torus.Prediction
open Torus.Vacuum.Slice.ScoreRows.Propagation.Assembly.Moving
open Torus.ParityClover
variable {N : Shape} {α : ℝ}

namespace Linked
variable (t : Linked r X ρ initial h) (i j : Fin (h.n+1))

abbrev LiftedFields := (i : Fin (h.n+1)) → (t.edge i).first.Tangent

def exitAt (x : t.LiftedFields) : (t.edge i).last.Tangent :=
  if a : i.val < h.n then
    Frame.pullTangent (t.join i ⟨i.val+1,by omega⟩ rfl) (x ⟨i.val+1,by omega⟩)
  else 0

lemma exit_eq (n : i.val+1 = j.val) (x : t.LiftedFields) :
    t.exitAt i x = Frame.pullTangent (t.join i j n) (x j) := by
  have d : i.val < h.n := by omega
  have e : j = ⟨i.val+1,Nat.succ_lt_succ d⟩ := Fin.ext n.symm
  subst j
  rw [exitAt,dif_pos d]

def Lifts (A : (t.edge j).first.Tangent) (x : t.LiftedFields) :=
  x j = A ∧ ∀ i : Fin (h.n+1), i < j → x i = lowLift (t.edge i).w.D (t.exitAt i x)

theorem lifts (A : (t.edge j).first.Tangent) : ∃ x, t.Lifts j A x := by
  induction j using Fin.induction with
  | zero =>
    exact ⟨Function.update (fun i => (0 : (t.edge i).first.Tangent)) 0 A,
      Function.update_self _ _ _,fun i e => (Fin.not_lt_zero i e).elim⟩
  | succ j ih =>
    let i := j.castSucc
    let B := Frame.pullTangent (t.join i j.succ rfl) A
    obtain ⟨x,hx,m⟩ := ih (lowLift (t.edge i).w.D B)
    let y := Function.update x j.succ A
    have e : y j.succ = A := Function.update_self _ _ _
    have k (a : Fin (h.n+1)) (g : a < j.succ) : y a = x a :=
      Function.update_of_ne g.ne _ _
    refine ⟨y,e,?_⟩
    intro a ha
    rw [k a ha]
    by_cases w : a = i
    · subst a
      rw [t.exit_eq i j.succ rfl,e]
      exact hx
    have lt : a < i := lt_of_le_of_ne (Nat.le_of_lt_succ ha) w
    let b : Fin (h.n+1) := ⟨a.val+1,by omega⟩
    have f : b < j.succ := Nat.succ_lt_succ lt
    rw [m a lt,t.exit_eq a b rfl,t.exit_eq a b rfl,k b f]

#print axioms exit_eq
#print axioms lifts
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
