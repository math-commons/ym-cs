import ParityBondPath
/-!
# Linear transport from a high test to an earlier retained field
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
variable {F G : Frame r X z}

def Frame.pullLinear (e : F = G) : G.Tangent →L[ℝ] F.Tangent := by
  subst G
  exact .id ℝ _

lemma Frame.pullLinear_apply (e : F = G) (B : G.Tangent) :
    Frame.pullLinear e B = Frame.pullTangent e B := by subst G; rfl

namespace Linked
variable (t : Linked r X ρ initial h) (i j : Fin (h.n+1))

def retreat (n : i.val+1 = j.val) : (t.edge j).first.Tangent →L[ℝ] (t.edge i).first.Tangent :=
  (YMCS.Curvature.Block.Route.lowMap (t.edge i).w.D).comp (Frame.pullLinear (t.join i j n))

lemma retreat_eq (n : i.val+1 = j.val) (A : (t.edge j).first.Tangent) :
    t.retreat i j n A = lowLift (t.edge i).w.D (Frame.pullTangent (t.join i j n) A) := by
  exact congrArg (lowLift (t.edge i).w.D) (Frame.pullLinear_apply (t.join i j n) A)

theorem backward (d : i ≤ j) :
    ∃ L : (t.edge j).first.Tangent →L[ℝ] (t.edge i).first.Tangent,
    ∀ B x, t.Lifts j B x → x i = L B := by
  induction j using Fin.induction with
  | zero =>
    have g : i = 0 := le_antisymm d (Fin.zero_le i)
    subst i
    exact ⟨.id ℝ _,fun B x e => e.1⟩
  | succ o ih =>
    rcases d.eq_or_lt with d|d
    · subst i
      exact ⟨.id ℝ _,fun B x e => e.1⟩
    obtain ⟨L,c⟩ := ih (Nat.le_of_lt_succ d)
    refine ⟨L.comp (t.retreat o.castSucc o.succ rfl),fun B x e => c _ x ⟨?_,?_⟩⟩
    · rw [e.2 _ (show o.castSucc < o.succ from Nat.lt_succ_self _),t.exit_eq o.castSucc o.succ rfl,e.1]
      exact (t.retreat_eq _ _ rfl B).symm
    · exact fun k u => e.2 _ (u.trans (show o.castSucc < o.succ from Nat.lt_succ_self _))

def back (d : i ≤ j) := (t.backward i j d).choose

theorem back_eq (d : i ≤ j) (B : (t.edge j).first.Tangent) (x : t.LiftedFields)
    (e : t.Lifts j B x) : t.back i j d B = x i := ((t.backward i j d).choose_spec B x e).symm

#print axioms retreat_eq
#print axioms backward
#print axioms back_eq
end Linked
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
