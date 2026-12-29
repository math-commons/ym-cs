import LoopMarkedFamilies

/-!
# The deterministic quadratic jet with the added cost of inherited activity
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

def inheritedPrice (s : Scale l m H) (ε δ : ℝ) (i : I) :=
  rootPrice4 hσ a F B anchor s ε δ i +
    2 * y * augmentedPrice hσ a F B anchor H₁ s i * (1048576*ε/δ)^2

def Near (s : Scale l m H) (E : Branch l M β₀ τ D) (t b ε δ : ℝ)
    (O : First l M) (L : Series J) : Prop :=
  ∀ i, ∃ Y : Series J, (∀ r : Here E e t b,
      ev r.x Y = localJet e S F B s ε δ O i r.x) ∧
    ∀ P, cost (outgoing p hσ (anchor i)) (retain P (touch (A i) L - Y)) ≤
        inheritedPrice hσ a F B anchor H₁ y s ε δ i

omit [Fintype J] in
lemma retain_add (P : (J →₀ ℕ) → Prop) (X Y : Series J) :
    retain P (X+Y) = retain P X + retain P Y := by
  apply YMCS.Degrees.same
  intro n
  simp only [retain_entry,AbsoluteSeries.add]
  split <;> simp

include u c src w hb forms in
theorem near_fourth {L L' : Series J} {O : First l M}
    (g : Rooted e S (∑ j, F j) A B s E t b ε δ G L)
    (g' : Rooted e S ((∑ j, F j) + y • ∑ j, H₁ j) A B s E t b ε δ G L')
    (f : Fourth p e hσ a S F A B anchor s E t b ε δ O L)
    (r : ∀ x, demand hσ a F q x + demand hσ a H₁ q₁ x ≤ quota s/2)
    (ty : 0 ≤ y) (hy : y ≤ 1)
    (h₀ : ∀ i, 2 * allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (h₁ : ∀ i, 2 * y * allowance hσ a (rootInput H₁ B i) (anchor i) s ≤ 1) :
    Near p e hσ a S F A B anchor H₁ y s E t b ε δ O L' := by
  intro i
  obtain ⟨Y,m,t₁⟩ := f i
  have t₂ := restore_inherited p e u c hσ a S F q A B anchor src w hb forms H₁ q₁ y g g'
    r ty hy i (h₀ i) (h₁ i)
  refine ⟨Y,m,?_⟩
  intro P
  rw [show touch (A i) L' - Y = (touch (A i) L - Y) + (touch (A i) L' - touch (A i) L)
    by abel,retain_add]
  exact (addCost _ _ _).trans (add_le_add (t₁ _) (t₂ _))

#print axioms retain_add
#print axioms near_fourth
end YMCS.Torus.WilsonLoop.Marked
