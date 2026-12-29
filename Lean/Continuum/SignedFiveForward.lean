import SignedFiveStaple
/-! A deterministic one-face test for the actual first-step kernel. -/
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
open Torus.Vacuum.Colour YMCS.LatticePaths
open YMCS.TreeQuotient (segment rev)
open scoped Matrix.Norms.L2Operator
variable {M : Shape} {l : ℕ+} {v ρ : ℝ} {R : ℕ}

open Real
variable {U : Field (Cells.fine l M)} {V : Field M}
def reachFace (l : ℕ+) := l.val + reach l

lemma at_neighbor {x : Site M} (h : Calm U (Cells.start l x) (reachFace l) v) (i : Axis) :
    Calm U (Cells.start l (Torus.step x i)) (reach l) v := by
  rw [← segment_end U]
  exact h.walk _ (by simp [YMCS.TreeQuotient.segment,reachFace])

theorem one_leg (h : LowNoise U V ρ) (b : 0 ≤ v) (e : Site M × Axis)
    (f : Calm U (Cells.start l e.1) (reach l) v) :
    op.d (V e) (Forest.straight l M U e) ≤ mismatchLimit l v ρ := by
  let g := Vacuum.predict l M U e
  refine (op.triangle _ g _).trans (add_le_add ?_ (local_prediction U e b f))
  rw [← op.right g⁻¹,mul_inv_cancel]
  change ‖(V e*g⁻¹).val-1‖ ≤ _
  have p := h e
  refine (le_sqrt (norm_nonneg _) (by linarith only [p,db ((V*(Vacuum.predict l M U)⁻¹) e)])).mpr ?_
  rw [wilson_norm]
  exact mul_le_mul_of_nonneg_left p (by norm_num)


theorem one_face (h : LowNoise U V ρ) (b : 0 ≤ v) (x : Site M)
    (f : Calm U (Cells.start l x) (reachFace l) v) (i j : Axis) :
    defect (face V x i j) ≤ (coarseLimit l v ρ)^2/2 := by
  have g := f.shorter (show reach l ≤ reachFace l from Nat.le_add_left _ _)
  let a (F : Field M) (p q : Axis) := F (x,p) * F (Torus.step x p,q)
  let S := Forest.straight l M U
  have d (p q : Axis) : op.d (a V p q) (a S p q) ≤
      mismatchLimit l v ρ + mismatchLimit l v ρ :=
    (mul_dist _ _ _ _).trans (add_le_add (one_leg h b (x,p) g)
      (one_leg h b (Torus.step x p,q) (at_neighbor f p)))
  have y (F : Field M) : op.d (face F x i j) 1 = op.d (a F i j) (a F j i) :=
    (forward_face F x i j).symm
  have e : op.d (a S j i) (a V j i) = op.d (a V j i) (a S j i) := norm_sub_rev _ _
  have r := local_straight U x b g i j
  rw [y] at r
  have t : op.d (face V x i j) 1 ≤ coarseLimit l v ρ := by
    rw [y,coarseLimit]
    change op.d (a S i j) (a S j i) ≤ _ at r
    refine (op.triangle _ (a S i j) _).trans ?_
    linarith only [d i j,d j i,e,op.triangle (a S i j) (a S j i) (a V j i),r]
  change ‖(face V x i j).val-1‖ ≤ coarseLimit l v ρ at t
  have q := pow_le_pow_left₀ (norm_nonneg _) t 2
  rw [wilson_norm] at q
  unfold Vacuum.defect
  linarith only [q]

end YMCS.Marked.Shell.LocalPhase
end
