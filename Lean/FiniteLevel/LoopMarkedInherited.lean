import LoopMarkedCutAlgebra

/-!
# Exact price for restoring an entire inherited activity family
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

def augmentedPrice (s : Scale l m H) (i : I) :=
  allowance hσ a (rootInput F B i) (anchor i) s + allowance hσ a (rootInput H₁ B i) (anchor i) s

include u c src w hb forms in
theorem restore_inherited {L L' : Series J}
    (g : Rooted e S (∑ j, F j) A B s E t b ε δ G L)
    (g' : Rooted e S ((∑ j, F j) + y • ∑ j, H₁ j) A B s E t b ε δ G L')
    (r : ∀ x, demand hσ a F q x + demand hσ a H₁ q₁ x ≤ quota s/2)
    (ty : 0 ≤ y) (hy : y ≤ 1) (i : I)
    (h₀ : 2 * allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (h₁ : 2 * y * allowance hσ a (rootInput H₁ B i) (anchor i) s ≤ 1) :
    ∀ P, cost (outgoing p hσ (anchor i)) (retain P (touch (A i) L' - touch (A i) L)) ≤
      2 * y * augmentedPrice hσ a F B anchor H₁ s i * (1048576*ε/δ)^2 := by
  have v (x) :
      demand hσ a (apart F B i) q x + demand hσ a (apart H₁ B i) q₁ x ≤ quota s/2 :=
    (add_le_add (apart_local hσ a F q B i x) (apart_local hσ a H₁ q₁ B i x)).trans (r x)
  obtain ⟨Y,h,d⟩ := discount_pair p e u c hσ a S (apart F B i) q (anchor i)
    (apart H₁ B i) y y src w q₁ (rootInput F B i) (rootInput H₁ B i) v h₀ h₁ ty hy ty
  have eq : touch (A i) L' - touch (A i) L = Y := by
    apply reads_here e hb forms
    intro r
    have q₀ : ev r.x (touch (A i) L' - touch (A i) L) =
        ev r.x (touch (A i) L') - ev r.x (touch (A i) L) :=
      map_sub (Evaluation.test (character r.x r.unit)) _ _
    rw [q₀,g' i r,g i r,cut_linear,touch_linear,d r,apart_sum,apart_sum]
    rfl
  intro P
  rw [eq]
  refine (retain_price _ _ _).trans (h.trans_eq ?_)
  unfold discountPrice augmentedPrice
  ring

#print axioms restore_inherited
end YMCS.Torus.WilsonLoop.Marked
