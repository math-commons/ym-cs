import LoopMarkedScaled

/-!
# Mixed logarithmic variation of the actual one-step signed mass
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

include u c src w in
theorem variation [Countable J] (a₀ : ∀ x, demand hσ a F q x ≤ quota s/2)
    (d : Real.exp 8 * (∑ i, cost (incoming hσ a o) (K₁ i)) ≤ quota s/2)
    (hy : |y| ≤ 1) (hk : |k| ≤ 1) (hz : |z₁| ≤ 1) :
    ∃ Y : Series J, cost (outgoing p hσ o) Y ≤
        (|z₁| + |y| * |k|) * (1048576*ε/δ)^2 ∧
      ∀ r : Here E e t b, ev r.x Y =
        relativeMass e S (scaledSum F R₁ y 1) (scaledSum K₁ R₂ z₁ k) s G ε δ r -
        relativeMass e S (scaledSum F R₁ 0 1) (scaledSum K₁ R₂ 0 k) s G ε δ r := by
  obtain ⟨Y,g,v⟩ := shift_reserved p e u c hσ (fun i => subst (F i) S) q
    (fun i => subst (K₁ i) S) o R₁ R₂ y k z₁ src
    (fun x => (direct_local p hσ a S F q w x).trans (a₀ x))
    ((mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => direct_price p hσ a S (K₁ i) o w)
      (Real.exp_pos _).le).trans d) hy hk hz
  refine ⟨Y,g,?_⟩
  intro r
  obtain ⟨d₁,d₀,b₁,b₀,t⟩ := v r.x r.unit r.v r.small r.matchAt r.form
  rw [scaled_relative p e hσ a S F K₁ R₁ R₂ y k z₁ src w r b₁,
    scaled_relative p e hσ a S F K₁ R₁ R₂ 0 k 0 src w r b₀] at t
  exact t

#print axioms variation
end YMCS.Torus.WilsonLoop.Marked
