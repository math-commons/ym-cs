import LoopMarkedChange

/-!
# The conditional row estimate for an incoming family of arbitrary external series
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

lemma angleRate (l : ℕ+) (hσ : 0 ≤ σ) : 0 ≤ (2*σ) * (1/(l.val:ℝ)) :=
  mul_nonneg (mul_nonneg zero_le_two hσ) (by positivity)

def incoming (x : Site (fine l M)) := w a (angleRate l hσ) {locate x}

def pull (F : Series K) := subst F S - subst F T

def InputBudget (ξ : ℝ) := Budget (TwoFields.mark p) (angleRate l hσ) a S T ξ

theorem pull_price (h : 0 ≤ ξ) (d : InputBudget p hσ a S T ξ) :
    cost (joint p hσ o) (pull S T R) ≤ cost (incoming hσ a o) R * ξ :=
  Budget.substitute _ _ _ _ _ h d _ _

def demand (x : Free l M) :=
  ∑ i, kernel σ x (q i) * cost (incoming hσ a (q i)) (F i)

theorem pull_local (h : 0 ≤ ξ) (d : InputBudget p hσ a S T ξ)
    (x : Free l M) :
    incident p (fun i => pull S T (F i)) q hσ x ≤ demand hσ a F q x * ξ := by
  rw [demand,sum_mul]
  apply sum_le_sum
  intro i _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (pull_price p hσ a S T (F i) (q i) h d)
    (Real.exp_pos _).le

include c u in
theorem pull_row [Countable J]
    (src : ExactSource s E t b ε δ G)
    (h : 0 ≤ ξ) (d : InputBudget p hσ a S T ξ)
    (loc : ∀ x, demand hσ a F q x * ξ ≤ 1/2) :
    ∃ Y : Series J,
      cost (outgoing p hσ o) Y ≤
        2 * Real.exp 8 * (cost (incoming hσ a o) R * ξ) * (1048576*ε/δ)^2 ∧
      Represents s E e t b G ε δ (fun i => pull S T (F i)) (pull S T R) Y := by
  obtain ⟨Y,r,j⟩ := marked p e u c hσ (fun i => pull S T (F i)) q (pull S T R) o src
    (fun x => (pull_local p hσ a S T F q h d x).trans (loc x))
  refine ⟨Y,r.trans ?_,j⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pull_price p hσ a S T R o h d) (by positivity)) (sq_nonneg _)

#print axioms pull_price
#print axioms pull_local
#print axioms pull_row
end YMCS.Torus.WilsonLoop.Marked
