import LoopMarkedWith

/-!
# The inherited contribution remains fourth order when its amplitude is quadratic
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
variable {l : ℕ+} {M : Shape} {n j : ℕ} {J K : Type} {m H σ τ β₀ t b ε δ ξ : ℝ}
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

variable
    (anchor : I → Site (fine l M))


variable (src : ExactSource s E t b ε δ G)
    (w : UnitRows p hσ a S) (co : Coordinated S A B)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : ∀ i, allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (hb : 0 < b) (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u))
variable (H₁ : Fin j → Series K) (q₁ : Fin j → Site (fine l M)) (y : ℝ)

lemma extra_fourth (i : I) {ρ : ℝ} (hy : y ≤ ρ*ε^2) (td : 0 < δ) :
    inheritedPrice hσ a F B anchor H₁ y s ε δ i ≤
      augmentedPrice hσ a F B anchor H₁ s i *
        (High.expense δ 4 + 2 * ρ * (1048576/δ)^2) * ε^4 := by
  have w₁ := allowance_nn (s:=s) hσ a (rootInput H₁ B i) (anchor i)
  have w : 0 ≤ augmentedPrice hσ a F B anchor H₁ s i :=
    add_nonneg (allowance_nn _ _ _ _) w₁
  unfold inheritedPrice rootPrice4
  have g := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
    (a:=allowance hσ a (rootInput F B i) (anchor i) s) w₁)
    (mul_nonneg (expense_nn td 4) (pow_nonneg (sq_nonneg ε) 2))
  rw [← pow_mul] at g
  refine (add_le_add g (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hy (by norm_num : (0:ℝ) ≤ 2)) w) (sq_nonneg _))).trans_eq ?_
  unfold augmentedPrice
  ring

#print axioms extra_fourth
end YMCS.Torus.WilsonLoop.Marked
