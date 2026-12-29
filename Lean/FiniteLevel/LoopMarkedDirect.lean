import LoopMarkedLogReserve

/-!
# Direct signed estimate needing only the unit angle rows of the unmarked lift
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

def allowance (s : Scale l m H) :=
  2*Real.exp 8 * cost (incoming hσ a o) R / quota s

lemma direct_price (w : UnitRows p hσ a S) :
    cost (joint p hσ o) (subst R S) ≤ cost (incoming hσ a o) R := by
  have b := AbsoluteComposition.move (TwoFields.mark p) (angleRate l hσ) a
    (angleRate l hσ) {locate o} id R S (fun _ _ => le_rfl) w
  rw [Set.image_id] at b
  exact b

lemma direct_local (w : UnitRows p hσ a S) (x : Free l M) :
    incident p (fun j => subst (F j) S) q hσ x ≤ demand hσ a F q x := by
  apply sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left (direct_price p hσ a S (F i) (q i) w) (Real.exp_pos _).le

include u c in
theorem direct_log [Countable J] (src : ExactSource s E t b ε δ G) (w : UnitRows p hσ a S)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : allowance hσ a R o s ≤ 1) :
    ∃ Y : Series J,
      cost (outgoing p hσ o) Y ≤ allowance hσ a R o s * (1048576*ε/δ)^2 ∧
      ReadsLog s E e t b G ε δ (fun i => subst (F i) S) (subst R S) Y := by
  have r : 2*Real.exp 8 * cost (joint p hσ o) (subst R S) / quota s ≤ allowance hσ a R o s :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (direct_price p hσ a S R o w)
      (by positivity)) (zero_le_one.trans quota_one)
  obtain ⟨Y,f,g⟩ := log_reserved p e u c hσ (fun i => subst (F i) S) q (subst R S) o src
    (fun x => (direct_local p hσ a S F q w x).trans (loc x)) (r.trans small)
  exact ⟨Y,f.trans (mul_le_mul_of_nonneg_right r (sq_nonneg _)),g⟩

#print axioms direct_price
#print axioms direct_local
#print axioms direct_log
end YMCS.Torus.WilsonLoop.Marked
