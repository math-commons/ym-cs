import LoopMarkedCrossExact
import LoopMarkedCommon

/-!
# A common unmarked quadratic source for all actual local logarithms
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.WilsonLoop.Marked
open YMCS.Vertices YMCS.CountableRows YMCS.Torus.Vacuum
open YMCS.Marked.Rows

open Cells Slice Slice.Continuation YMCS.Ward.Path
open YMCS.AbsoluteSeries YMCS.SpatialCost YMCS.RowSubstitution YMCS.AbsoluteComposition
variable {l : ℕ+} {M : Shape} {n : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
    {D : Field (fine l M) → ℝ} {G : Field (fine l M) → ℂ}
    {s : Scale l m H} {E : Branch l M β₀ τ D}
    (p : J → Point (fine l M) 1) (e : AngleSlot M ↪ J)
    (u : ∀ i, p (e i) = TwoFields.corners l M i)
    (c : σ ≤ rateOut s) (hσ : 0 ≤ σ)
    (a : K → Point (fine l M) 1)
    (S T : K → TwoFields.Mixed l M J)
    (F : Fin n → Series K) (q : Fin n → Site (fine l M))
    (R : Series K) (o : Site (fine l M))
open YMCS.Evaluation YMCS.Occurrence
variable {I : Type} (A : I → Set J) (B : I → Set K)
    (z : ∀ i j, e j ∉ A i)



theorem expense_nn {δ : ℝ} (h : 0 < δ) (n : ℕ) : 0 ≤ High.expense δ n := by
  unfold High.expense YMCS.Curvature.Jet.reserve
  exact mul_nonneg (pow_nonneg (High.ceiling_pos h).le _) (tsum_nonneg (fun _ => by positivity))

variable {O : First l M}
include u c in
theorem direct_cross [Countable J] (src : ExactFirst s E t b ε δ G O) (w : UnitRows p hσ a S)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : allowance hσ a R o s ≤ 1) :
    ∃ Y : Series J,
      cost (outgoing p hσ o) Y ≤ allowance hσ a R o s * (High.expense δ 4 * ε^4) ∧
      ReadsCross s E e t b G ε δ (fun i => subst (F i) S) (subst R S) O Y := by
  have r : 2*Real.exp 8 * cost (joint p hσ o) (subst R S) / quota s ≤ allowance hσ a R o s :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (direct_price p hσ a S R o w)
      (by positivity)) (zero_le_one.trans quota_one)
  obtain ⟨Y,f,g⟩ := cross_reserved p e u c hσ (fun i => subst (F i) S) q (subst R S) o src
    (fun x => (direct_local p hσ a S F q w x).trans (loc x)) (r.trans small)
  exact ⟨Y,f.trans (mul_le_mul_of_nonneg_right r (mul_nonneg (expense_nn (physical_disc src.source).2.1 _) (by positivity))),g⟩


lemma subtract_read {Y Z : Series J}
    (h : ReadsLog s E e t b G ε δ (fun i => subst (F i) S) (subst R S) Y)
    (g : ReadsCross s E e t b G ε δ (fun i => subst (F i) S) (subst R S) O Z)
    (r : Here E e t b) :
    ev r.x (Y-Z) = approx (fun i => subst (F i) S) (subst R S) s ε δ r.x (O (r.x ∘ e)) := by
  have a := (h r.x r.unit r.v r.small r.matchAt r.form).2.2
  have b₀ := (g r.x r.unit r.v r.small r.matchAt r.form).2.2
  change Evaluation.test (character r.x r.unit) _ = _
  rw [map_sub,a,← b₀,add_sub_cancel_right]

#print axioms expense_nn
#print axioms direct_cross
#print axioms subtract_read
end YMCS.Torus.WilsonLoop.Marked
