import LoopMarkedPairBudget

/-!
# A real two-slot bound for every projection of the common signed update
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

variable [Fintype J]
    (anchor : I → Site (fine l M))


variable (src : ExactSource s E t b ε δ G)
    (w : UnitRows p hσ a S) (co : Coordinated S A B)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : ∀ i, allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (hb : 0 < b) (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u))

include u c z src w co hb forms in
theorem slot_pair {L : Series J}
    (g : Rooted e S (∑ k, F k) A B s E t b ε δ G L)
    (d : ∀ x, demand hσ a F q x ≤ quota s/4)
    (i j : I) (hi : 2 * single hσ a F B anchor s i ≤ 1)
    (hj : 2 * single hσ a F B anchor s j ≤ 1) :
    ∀ P, cost (outgoing p hσ (anchor i)) (touch (A j) (touch (A i) (retain P L))) ≤
      overlapPrice hσ a F B anchor s ε δ i j := by
  let y := 2 * single hσ a F B anchor s j
  obtain ⟨T₀,k₀,k₁⟩ := pair_scaled (s:=s) hσ a (rootInput F B j) (anchor j)
  change y • T₀ = rootInput F B j at k₁
  let F₀ := apart (apart F B i) B j
  let H₀ : Fin 1 → Series K := fun _ => cut (B i) T₀
  let q₀ : Fin 1 → Site (fine l M) := fun _ => anchor j
  have loc₀ (x : Free l M) : demand hσ a F₀ q x + demand hσ a H₀ q₀ x ≤ quota s/2 := by
    have h := (apart_local hσ a (apart F B i) q B j x).trans
      ((apart_local hσ a F q B i x).trans (d x))
    have r := normalized_demand hσ a (anchor j)
      ((mul_le_mul_of_nonneg_left (retain_price (misses (B i)) _ _) (Real.exp_pos _).le).trans k₀) x
    exact (add_le_add h r).trans_eq (by ring)
  have m₀ : 2 * allowance hσ a (cut (B j) (rootInput F B i)) (anchor i) s ≤ 1 :=
    (mul_le_mul_of_nonneg_left (cut_allowance _ _ _ _ _) (by norm_num : (0:ℝ) ≤ 2)).trans hi
  have m₁ : 2 * 1 * allowance hσ a (touch (B j) (rootInput F B i)) (anchor i) s ≤ 1 := by
    rw [mul_one]
    exact (mul_le_mul_of_nonneg_left (touch_allowance _ _ _ _ _)
      (by norm_num : (0:ℝ) ≤ 2)).trans hi
  have ny : 0 ≤ y := mul_nonneg (by norm_num) (allowance_nn _ _ _ _)
  obtain ⟨Y,h,f⟩ := discount_pair p e u c hσ a S F₀ q (anchor i)
    H₀ y 1 src w q₀ _ _ loc₀ m₀ m₁ ny hj zero_le_one
  have eq : touch (A j) (touch (A i) L) = Y := by
    apply reads_here e hb forms
    intro r
    rw [both_log e S _ A B z co g i j r,f r]
    simp only [F₀,H₀,apart_sum,Fin.sum_univ_one,← cut_scalar,k₁,rootInput,cut_touch (B i) (B j),
      one_smul,split_touch]
  intro P
  rw [select_touch,select_touch,eq]
  exact (retain_price _ _ _).trans (h.trans (overlap_discount hσ a F B anchor i j))

#print axioms slot_pair
end YMCS.Torus.WilsonLoop.Marked
