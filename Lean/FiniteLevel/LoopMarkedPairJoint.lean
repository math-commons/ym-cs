import LoopMarkedPair

/-!
# One common update satisfying single-root, two-root and inherited estimates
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

variable [Fintype J]
    (anchor : I → Site (fine l M))


variable (src : ExactSource s E t b ε δ G)
    (w : UnitRows p hσ a S) (co : Coordinated S A B)
    (loc : ∀ x, demand hσ a F q x ≤ quota s/2)
    (small : ∀ i, allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (hb : 0 < b) (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u))
variable (H₁ : Fin j → Series K) (q₁ : Fin j → Site (fine l M)) (y : ℝ)
variable [Fintype I] [Nonempty I] {O : First l M}
    (r₀ : ExactFirst s E t b ε δ G O)
    (r : ∀ x, demand hσ a F q x + demand hσ a H₁ q₁ x ≤ quota s/4)
    (ty : 0 ≤ y) (hy : y ≤ 1)
    (h : ∀ i, 2 * augmentedPrice hσ a F B anchor H₁ s i ≤ 1)
    (f₀ : cut (unionAt B univ) (∑ j, F j) = 0)
    (f₁ : cut (unionAt B univ) (∑ j, H₁ j) = 0)

def Pairs (s : Scale l m H) (ε δ : ℝ) (L : Series J) : Prop :=
  ∀ i j, ∀ P, cost (outgoing p hσ (anchor i)) (touch (A j) (touch (A i) (retain P L))) ≤
    overlapPrice hσ a F B anchor s ε δ i j

omit [Fintype I] [Nonempty I] in
lemma combined_single (i : I) (ty : 0 ≤ y) (hy : y ≤ 1) :
    single hσ a (families F H₁ y) B anchor s i ≤ augmentedPrice hσ a F B anchor H₁ s i := by
  rw [single,rootInput,families_sum,touch_linear]
  refine (allowance_add _ _ _ _ _ ty).trans (add_le_add le_rfl ?_)
  exact mul_le_of_le_one_left (allowance_nn _ _ _ _) hy

include u c z r₀ w co hb forms r ty hy h f₀ f₁ in
theorem joint_pair :
    ∃ L, Whole e S ((∑ j, F j) + y • ∑ j, H₁ j) s E t b ε δ G L ∧
      Incident p hσ A anchor L
        (rateBill hσ a (families F H₁ y) B anchor s ε δ) ∧
      Near p e hσ a S F A B anchor H₁ y s E t b ε δ O L ∧
      Pairs p hσ a (families F H₁ y) A B anchor s ε δ L := by
  have loc' (x) := (r x).trans (show quota s/4 ≤ quota s/2 by linarith [quota_one (s:=s)])
  have a₀ (i : I) : 2 * allowance hσ a (rootInput F B i) (anchor i) s ≤ 1 := by
    refine le_trans ?_ (h i)
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (allowance_nn _ _ _ _)) (by norm_num)
  have a₁ (i : I) : 2 * y * allowance hσ a (rootInput H₁ B i) (anchor i) s ≤ 1 := by
    refine le_trans ?_ (h i)
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    exact (mul_le_of_le_one_left (allowance_nn _ _ _ _) hy).trans
      (le_add_of_nonneg_left (allowance_nn _ _ _ _))
  obtain ⟨L,hL,g,bL,kL⟩ := with_inherited p e u c hσ a S F q A B z anchor w co hb forms H₁ q₁ y
    r₀ loc' ty hy a₀ a₁ f₀ f₁
  have t₀ (i : I) : 2 * single hσ a (families F H₁ y) B anchor s i ≤ 1 :=
    (mul_le_mul_of_nonneg_left (combined_single _ _ _ _ _ _ _ _ ty hy)
      (by norm_num : (0:ℝ) ≤ 2)).trans (h i)
  rw [← families_sum] at g
  refine ⟨L,hL,bL,kL,?_⟩
  intro i j
  exact slot_pair p e u c hσ a S _ (Fin.append q q₁) A B z anchor r₀.source w co hb forms g
    (fun x => (families_demand _ _ _ _ _ _ _ ty hy x).trans (r x)) i j (t₀ i) (t₀ j)

#print axioms combined_single
#print axioms joint_pair
end YMCS.Torus.WilsonLoop.Marked
