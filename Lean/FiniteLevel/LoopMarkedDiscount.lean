import LoopMarkedSwingPair

/-!
# Restored target amplitudes with separate shared and disjoint variation costs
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


variable (K₁ : Fin j → Series K) (R₁ : Fin n → Prop) (R₂ : Fin j → Prop)
    (y k z₁ : ℝ) (src : ExactSource s E t b ε δ G) (w : UnitRows p hσ a S)
variable (q₁ : Fin j → Site (fine l M)) (R₀ R₁' : Series K)

def discountPrice (s : Scale l m H) (ε δ : ℝ) :=
  (2 * z₁ * allowance hσ a R₁' o s + 2 * y * allowance hσ a R₀ o s) *
    (1048576 * ε / δ)^2

include u c src w in
theorem discount_pair [Countable J]
    (a₀ : ∀ x, demand hσ a F q x + demand hσ a K₁ q₁ x ≤ quota s/2)
    (h₀ : 2 * allowance hσ a R₀ o s ≤ 1)
    (h₁ : 2 * z₁ * allowance hσ a R₁' o s ≤ 1)
    (ty : 0 ≤ y) (hy : y ≤ 1) (tz : 0 ≤ z₁) :
    ∃ Y : Series J, cost (outgoing p hσ o) Y ≤
        discountPrice hσ a o y z₁ R₀ R₁' s ε δ ∧
      ∀ r : Here E e t b, ev r.x Y =
        relativeMass e S ((∑ i, F i) + y • ∑ i, K₁ i) (R₀ + z₁ • R₁') s G ε δ r -
        relativeMass e S (∑ i, F i) R₀ s G ε δ r := by
  obtain ⟨L,h,g⟩ := pair_scaled (s:=s) hσ a R₀ o
  obtain ⟨M₁,j,f⟩ := pair_scaled (s:=s) hσ a R₁' o
  let r := 2 * allowance hσ a R₀ o s
  let t₁ := 2 * z₁ * allowance hσ a R₁' o s
  have hr : 0 ≤ r := mul_nonneg (by norm_num) (allowance_nn _ _ _ _)
  have ht : 0 ≤ t₁ := mul_nonneg (by positivity) (allowance_nn _ _ _ _)
  have e₁ : t₁ • M₁ = z₁ • R₁' := by
    rw [show t₁ = z₁*(2*allowance hσ a R₁' o s) by unfold t₁; ring,mul_smul,f]
  obtain ⟨Y,hY,v⟩ := pair_variation p e u c hσ a S F q o K₁ y r t₁ src w q₁ L M₁ a₀
    (by rw [mul_add]; linarith) (by rwa [abs_of_nonneg ty]) (by rwa [abs_of_nonneg hr])
    (by rwa [abs_of_nonneg ht])
  rw [abs_of_nonneg ty,abs_of_nonneg hr,abs_of_nonneg ht] at hY
  refine ⟨Y, hY.trans_eq ?_,?_⟩
  · unfold discountPrice t₁ r
    ring
  change r • L = R₀ at g
  simp only [g,e₁] at v
  exact v

#print axioms discount_pair
end YMCS.Torus.WilsonLoop.Marked
