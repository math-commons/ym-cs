import LoopMarkedNear

/-!
# One-step signed construction separating a deterministic family and an inherited one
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
    (r : ∀ x, demand hσ a F q x + demand hσ a H₁ q₁ x ≤ quota s/2)
    (ty : 0 ≤ y) (hy : y ≤ 1)
    (h₀ : ∀ i, 2 * allowance hσ a (rootInput F B i) (anchor i) s ≤ 1)
    (h₁ : ∀ i, 2 * y * allowance hσ a (rootInput H₁ B i) (anchor i) s ≤ 1)
    (f₀ : cut (unionAt B univ) (∑ j, F j) = 0)
    (f₁ : cut (unionAt B univ) (∑ j, H₁ j) = 0)

include u c z r₀ w co hb forms r ty hy h₀ h₁ f₀ f₁ in
theorem with_inherited :
    ∃ L, Whole e S ((∑ j, F j) + y • ∑ j, H₁ j) s E t b ε δ G L ∧
      Rooted e S ((∑ j, F j) + y • ∑ j, H₁ j) A B s E t b ε δ G L ∧
      Incident p hσ A anchor L
        (rateBill hσ a (families F H₁ y) B anchor s ε δ) ∧
      Near p e hσ a S F A B anchor H₁ y s E t b ε δ O L := by
  have loc₀ (x) := (le_add_of_nonneg_right
    (demand_nn hσ a H₁ q₁ x)).trans (r x)
  have loc₁ (x) := (families_demand hσ a F q H₁ q₁ y ty hy x).trans (r x)
  have small₀ (i : I) : allowance hσ a (rootInput F B i) (anchor i) s ≤ 1 := by
    linarith [h₀ i]
  have small₁ (i : I) := families_allowance hσ a F B anchor H₁ y ty i (h₀ i) (h₁ i)
  have free : cut (unionAt B univ) (∑ j, families F H₁ y j) = 0 := by
    rw [families_sum,cut_linear,f₀,f₁,smul_zero,add_zero]
  obtain ⟨L,hL,_,aL⟩ := fourth_step p e u c hσ a S F q A B z anchor r₀ w co loc₀ small₀ hb forms f₀
  obtain ⟨T,hT,aT⟩ := direct_step p e u c hσ a S (families F H₁ y) (Fin.append q q₁) A B z
    anchor r₀.source w co loc₁ small₁ hb forms free
  have iL := whole_rooted p e u c hσ a S F q A B z anchor r₀.source w co loc₀ small₀ hb forms f₀ hL
  have iT := whole_rooted p e u c hσ a S (families F H₁ y) (Fin.append q q₁) A B z
    anchor r₀.source w co loc₁ small₁ hb forms free hT
  rw [families_sum] at iT hT
  exact ⟨T,hT,iT,aT,near_fourth p e u c hσ a S F q A B anchor r₀.source w hb forms H₁ q₁ y
    iL iT aL r ty hy h₀ h₁⟩

#print axioms with_inherited
end YMCS.Torus.WilsonLoop.Marked
