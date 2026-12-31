import SchurControl
import SchurLowLift
/-!
# All positive Schur metrics have the same null fields
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate RealInnerProductSpace
namespace YMCS.Curvature.Block
open YMCS.Torus YMCS.Torus.Cells YMCS.FourierMinimum
variable {M : Shape} {β τ : ℝ} {C D : Schur.Cov M}

theorem action_null (c : Schur.Positive C) (d : Schur.Positive D) (a : Schur.Data M)
    (h : Schur.action C a = 0) : Schur.action D a = 0 := by
  have t := (Schur.cost_zero c (Schur.current C a)).mp h
  rw [← Schur.self d,Schur.dual c _ (Schur.horizontal d _),t]
  simp

theorem metric_null (c : Schur.Positive C) (d : Schur.Positive D) (A : Fields M)
    (h : metric β C A A = 0) : metric β D A A = 0 := by
  rw [metric_self c] at h
  have h := (sum_eq_zero_iff_of_nonneg (f:=fun i => Schur.value β C (angle A i))
    (fun _ _ => Schur.cost_nonneg c _)).mp h
  rw [metric_self d]
  exact sum_eq_zero fun i k => action_null c d _ (h i k)

theorem metric_wilson (a : 0 ≤ β) (A : Fields M) :
    metric β (Schur.wilson M) A A = β * curvatureEnergy A := by
  rw [metric_self (Schur.wilson_pos M),curvatureEnergy,mul_sum]
  exact sum_congr rfl fun _ _ => Schur.wilson_value a _

theorem metric_zero_iff (c : Schur.Positive C) (a : 0 < β) (A : Fields M) :
    metric β C A A = 0 ↔ curvatureEnergy A = 0 := by
  have u : metric β (Schur.wilson M) A A = 0 ↔ curvatureEnergy A = 0 := by
    rw [metric_wilson a.le,mul_eq_zero,or_iff_right a.ne']
  exact ⟨fun h => u.mp (metric_null c (Schur.wilson_pos _) _ h),
    fun h => metric_null (Schur.wilson_pos _) c _ (u.mpr h)⟩

lemma penalty_nonneg {b : ℝ} (hb : 0 ≤ b) (x : Fields M) : 0 ≤ penalty b x x :=
  sum_nonneg fun _ _ => mul_nonneg hb (sum_nonneg fun _ _ =>
    sum_nonneg fun _ _ => mul_self_nonneg _)

open YMCS.Torus.Vacuum YMCS.Torus.Vacuum.Slice
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Torus.Vacuum.Slice.Continuation YMCS.Torus.Vacuum.Comparison
variable {l : ℕ+} {U : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ}

theorem low_null (B : Branch l M β τ A) (old : Solved τ (fine l M) β U A)
    (ht : 0 < τ) {x : Fields M} (f : curvatureEnergy x = 0) :
    curvatureEnergy (lowLift B x) = 0 := by
  have a := Schur.history (solved_history old)
  have c := a.2.1
  have b := a.1
  have e := low_cost B old ht x
  rw [joined_eq c,(metric_zero_iff (Schur.pos_step ht c) (div_pos b (by positivity)) x).mpr f] at e
  apply (metric_zero_iff c b _).mp
  exact le_antisymm ((le_add_of_nonneg_right (penalty_nonneg
    (by positivity : 0 ≤ β/l.val/τ) _)).trans_eq e) (metric_nn c _)

#print axioms metric_zero_iff
#print axioms low_null
end YMCS.Curvature.Block
end
