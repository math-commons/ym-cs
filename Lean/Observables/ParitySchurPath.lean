import ParitySchurEdge
import JetSplitHistory
/-!
# The successive Schur covariances on the linked signed history

Use continuity of the following input to solve each intermediate
output. No continuity assertion is needed for the terminal action.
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
abbrev Frame.Response (f : Frame r X z) := ResponseState f.Tangent

structure SchurPath (frame : ℕ → Frame r X z) (n : ℕ) where
  start : (frame 0).wilsonAction
  step : ∀ i : Fin (n+1), SchurEdge (frame i) (frame (i.val+1))

namespace Linked
variable (t : Linked r X ρ initial h)
abbrev Cores := ∀ i, (t.edge i).Core

def pairCores (q : t.Readings) : t.Cores :=
  fun i => pairCore (q i).realPair

def schur (ht : 0 < τ) (T : t.Cores) : SchurPath t.frame h.n where
  start := t.initialAction
  step i := by
    rw [← t.before i,← t.after i]
    exact (t.edge i).edgeOf ht ((t.edge i).form (T i))

theorem schur_at (ht : 0 < τ) (T : t.Cores) (i : Fin (h.n+1)) :
    HEq ((t.schur ht T).step i) ((t.edge i).edgeOf ht ((t.edge i).form (T i))) := by
  simp only [schur]
  have cast {A B : Type} (e : A = B) (b : B) : HEq (Eq.mpr e b) b := by subst B; rfl
  exact (cast _ _).trans (cast _ _)
end Linked

namespace SchurPath
variable {f : ℕ → Frame r X z} {n : ℕ} (a : SchurPath f n)

def cov : ∀ j, (f j).Cov
  | 0 => Schur.wilson _
  | j+1 => if u : j < n+1 then (a.step ⟨j,u⟩).next (cov j) else Schur.wilson _

lemma advance_cov (i : Fin (n+1)) :
    a.cov (i.val+1) = (a.step i).next (a.cov i) := by
  rw [cov,dif_pos i.isLt]

theorem solved (i : Fin (n+1)) : (f i).ready (a.cov i) := by
  obtain ⟨j,b⟩ := i
  change (f j).ready (a.cov j)
  induction j with
  | zero =>
    rw [cov,Frame.ready,a.start]
    exact Solved.start _ (a.step 0).positive
  | succ j ih =>
    have u : j < n+1 := by omega
    rw [cov,dif_pos u]
    exact (a.step ⟨j,u⟩).solves _ (ih u) (a.step ⟨j+1,b⟩).continuous

theorem endpoint (i : Fin (n+1)) :
    Schur.History (f (i.val+1)).grid (f (i.val+1)).scale (a.cov (i.val+1)) := by
  rw [advance_cov]
  exact (a.step i).follows _ (a.solved i)

def terminal : (f (n+1)).Noise (a.cov (n+1)) := .finish (a.endpoint (Fin.last n))

#print axioms Linked.schur_at
#print axioms solved
#print axioms endpoint
#print axioms terminal
end SchurPath
end Carry
end YMCS.Marked.XJ.Match.Compatible
end
