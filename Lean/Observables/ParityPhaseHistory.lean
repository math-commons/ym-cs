import ParityPhaseTransfer
/-!
# The signed law and the Gaussian phase on a whole aligned history
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
variable (ht : 0 < τ) (q : t.Readings)
open Flow
open Carry.Phase

theorem phase_history (i : Fin (A.h.n+1)) :
    Charged (d:=(t.edge i).first) (t.edge i).w.J (A.gaussState t ht q i) := by
  induction i using Fin.induction with
  | zero =>
    obtain ⟨x,e⟩ := A.start_state t ht q
    have j : (t.edge 0).w.J = Laws.start _ (t.edge 0).first.scale 1 := t.start_law
    rw [e,j]
    exact ⟨_,Phase.start (d:=(t.edge 0).first) (t.edge 0).w.prev.pos rfl⟩
  | succ i ih =>
    apply Phase.splice (d:=(t.edge i.castSucc).last)
      (J:=(t.edge i.castSucc).w.J.out (t.edge i.castSucc).w.U.cut (t.edge i.castSucc).w.hs)
      (t.join i.castSucc i.succ rfl) (Sigma.mk.inj (t.successive i.castSucc i.succ rfl)).2
    unfold gaussState
    rw [t.local_next ht q i.castSucc i.succ rfl]
    exact Phase.advance (t.edge i.castSucc) ht (t.pairCores q i.castSucc)
      (q i.castSucc).realMean ih (A.quadratic_states t ht q _)

#print axioms phase_history
end Aligned
end YMCS.Torus.ParityClover.Grid
end
