import LevelSpreadPath
/-!
# Counting sites in cells and charging coarse anchors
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
lemma inj {α β : Type} [Fintype α] [Fintype β] {f : α → β} (hf : Function.Injective f)
    {g : β → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x, g (f x) ≤ ∑ y, g y := by
  rw [← sum_image hf.injOn]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun y _ _ => hg y)

lemma cells_inj (l : ℕ+) (M : Shape) :
    Function.Injective (fun x : Site (fine l M) => (parent l M x,residue l M x)) := by
  intro x y eq
  obtain ⟨a,b⟩ := Prod.mk.inj eq
  funext i
  have t := congrArg ZMod.val (congrFun a i)
  have h (z : Site (fine l M)) : (parent l M z i).val = (z i).val / l.val := by
    exact ZMod.val_natCast_of_lt ((Nat.div_lt_iff_lt_mul l.property).mpr
      ((ZMod.val_lt _).trans_eq (Nat.mul_comm _ _)))
  rw [h,h] at t
  have w : (x i).val % l.val = (y i).val % l.val := congrArg Fin.val (congrFun b i)
  have e : (x i).val = (y i).val := by
    simpa [t,w] using (Nat.mod_add_div (x i).val l.val).symm.trans
      (by rw [w,t,Nat.mod_add_div] : _ = (y i).val)
  exact (ZMod.natCast_zmod_val _).symm.trans ((congrArg (fun n : ℕ => (n : ZMod
    (fine l M i).val)) e).trans (ZMod.natCast_zmod_val _))

def mult (l : ℕ+) := (Fintype.card (Residue l) : ℝ)

theorem parent_count (l : ℕ+) {g : Site M → ℝ} (hg : ∀ x, 0 ≤ g x) :
    ∑ x, g (parent l M x) ≤ mult l * ∑ x, g x := by
  have z := inj (cells_inj l M) (g:=fun p => g p.1) (fun p => hg _)
  simpa [Fintype.sum_prod_type,mult,mul_sum] using z

theorem charge_count (Y : Field (fine l M)) :
    ∑ x, Tent.charge Y (Cells.start l x) 1 ≤ Mixed.volume 1 * (4 * energy Y) :=
  (inj (f:=Cells.start l) (g:=fun x => Tent.charge Y x 1)
    (Function.LeftInverse.injective (g:=parent l M) parent_start)
    (fun _ => Tent.charge_nn _ _ _)).trans (Tent.bill _ zero_lt_one)

#print axioms parent_count
#print axioms charge_count

end Spread

end YMCS.Level.PureGuard
