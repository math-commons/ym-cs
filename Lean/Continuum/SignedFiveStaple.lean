import SignedFiveWalk
/-! Local prediction bounds for the actual normalized staple averages. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}

open Torus.Cells Torus.Vacuum.Forest Torus.Vacuum.Slice
open Torus.Vacuum.Colour YMCS.LatticePaths Torus.Schur.Estimate
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}

variable (U : Field (Cells.fine l M))
def reach (l : ℕ+) := 14*l.val+2

theorem local_straight (x : Site M) (b : 0 ≤ v)
    (h : Calm U (Cells.start l x) (reach l) v) (i j : Axis) :
    op.d (face (Forest.straight l M U) x i j) 1 ≤ (4*(l.val:ℝ))^2 * Real.sqrt (2*v) := by
  change ‖(face (Forest.straight l M U) x i j).val - 1‖ ≤ _
  rw [← forward_face]
  have m := permute_close U (Cells.start l x)
    (List.perm_append_comm (l₁ := segment i l.val) (l₂ := segment j l.val)) b
      (h.shorter (by simp [reach,YMCS.TreeQuotient.segment]; omega))
  rw [Links.join,Links.join,segment_end,segment_end] at m
  refine m.trans_eq ?_
  simp only [List.length_append,YMCS.TreeQuotient.segment,List.length_replicate,Nat.cast_add]
  ring

theorem local_prediction (e : Site M × Axis) (g : 0 ≤ v)
    (h : Calm U (Cells.start l e.1) (reach l) v) :
    op.d (Vacuum.predict l M U e) (Forest.straight l M U e) ≤ 2*legPrice l v := by
  let f (z : Seeds l) := (links U).along (Cells.start l e.1) (staple l e.2 z)
  have a (z : Seeds l) : op.d (f z) (Forest.straight l M U e) ≤ legPrice l v := by
    refine (short_detour U (Cells.start l e.1) (walks l z) (segment e.2 l.val) g
      (h.shorter (by have := YMCS.MeanSeries.walk_length l z
                     simp [YMCS.TreeQuotient.segment,reach]
                     omega))).trans ?_
    have b : ((walks l z).length:ℝ) ≤ 6*(l.val:ℝ) := by
      exact_mod_cast (YMCS.MeanSeries.walk_length l z).trans (by omega :
        6*(l.val-1) ≤ 6*l.val)
    simp only [legPrice,YMCS.TreeQuotient.segment,List.length_replicate]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (Real.sqrt_nonneg _)
  exact (project_or_straight _ _ _ rfl).trans
    (mul_le_mul_of_nonneg_left (average_straight _ f a) (by norm_num))

end YMCS.Marked.Shell.LocalPhase
end
