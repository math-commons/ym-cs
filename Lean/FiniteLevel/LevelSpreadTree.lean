import LevelSpreadPath
/-!
# Local cost for tree projection and averaged prediction
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
namespace Spread
open YMCS.Ward.Path YMCS.LatticePaths
open ScoreRows.Propagation.VacuumDensity
open ScoreRows.Propagation.Assembly.Moving.Retained
open YMCS.TreeQuotient (segment rev)
variable {l : ℕ+} {M : Shape} {U : Field M} {Y : Field (fine l M)}
  {x o : Site M} {i j : Axis} {p q : List Dir} {ε a b c : ℝ} {m n : ℕ}
open Schur.Estimate
variable {V : Field M} {y : Site (fine l M)}
def err (Y : Field (fine l M)) (x : Site M) :=
  Tent.cap 1 (3*l.val) (Tent.charge Y (Cells.start l x) 1)

lemma err_nn (Y : Field (fine l M)) (x : Site M) : 0 ≤ err Y x := sqrt_nonneg _

theorem tree (Y : Field (fine l M)) (y : Site (fine l M)) (i : Axis) :
    op.d (project l M Y (y,i)) (spread l (straight l M Y) (y,i)) ≤
      (8*(l.val:ℝ))^2 * err Y (parent l M y) := by
  let s := residue l M y
  have t : (leg s ++ [(i,false)]).length ≤ 4*l.val := by
    rw [List.length_append,List.length_singleton]
    exact (Nat.add_le_add (leg_short s) (show 1 ≤ l.val from l.property)).trans_eq (by ring)
  have z := perm (path_perm s i) (U:=Y) (x:=Cells.start l (parent l M y))
    (fun w hw => Tent.neighborhood Y _ (3*l.val) zero_lt_one w (by
      rw [← (path_perm s i).length_eq] at hw
      omega)) (err_nn Y _)
  unfold s at z
  rw [tree_edge,tree_other] at z
  have eq : op.d (project l M Y (y,i)) (spread l (straight l M Y) (y,i)) =
      op.d (frame l M Y y * Y (y,i)) (spread l (straight l M Y) (y,i) *
        frame l M Y (Torus.step y i)) := by
    rw [← op.right (frame l M Y (Torus.step y i)),Vacuum.project,rotate,mul_assoc,
      inv_mul_cancel,mul_one]
  rw [eq]
  refine z.trans ?_
  rw [← (path_perm s i).length_eq]
  have d₀ : ((leg s ++ [(i,false)]).length:ℝ) ≤ 4*l.val := by exact_mod_cast t
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (by change ((leg s ++ [(i,false)]).length:ℝ) + _ ≤ _; unfold s at *; linarith) 2)
    (err_nn _ _)

theorem segment_bound (Y : Field (fine l M)) (e : Site M × Axis) :
    op.d (Vacuum.predict l M Y e) (straight l M Y e) ≤
      2*((14*(l.val:ℝ))^2 * err Y e.1) := by
  let f (z : Seeds l) := (links Y).along (Cells.start l e.1) (staple l e.2 z)
  have a₀ (z : Seeds l) : op.d (f z) (straight l M Y e) ≤
      (14*(l.val:ℝ))^2 * err Y e.1 := by
    have t := YMCS.MeanSeries.walk_length l z
    refine (detour (U:=Y) (x:=Cells.start l e.1) (walks l z) (segment e.2 l.val)
      (fun w hw => Tent.neighborhood Y _ (3*l.val) zero_lt_one w (by
        simp only [YMCS.TreeQuotient.segment,List.length_replicate] at hw
        omega)) (err_nn _ _)).trans ?_
    have b₀ : ((walks l z).length:ℝ) ≤ 6*(l.val:ℝ) := by
      exact_mod_cast t.trans (by omega : 6*(l.val-1) ≤ 6*l.val)
    simp only [YMCS.TreeQuotient.segment,List.length_replicate]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) (by linarith) 2)
      (err_nn _ _)
  exact (project_or_straight _ _ _ rfl).trans
    (mul_le_mul_of_nonneg_left (average_straight _ f a₀) (by norm_num))

#print axioms tree
#print axioms segment_bound

end Spread

end YMCS.Level.PureGuard
