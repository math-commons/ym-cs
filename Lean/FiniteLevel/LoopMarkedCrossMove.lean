import LoopMarkedCrossCommon
import LoopMarkedMove

/-!
# One chart and one ordinary first-order sector for every marked fourth-order update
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

open YMCS.MeanSeries
open ScoreRows.Propagation.Assembly.Moving
variable {U : Type}

variable {s₀ : Scale l m H} {R₀ K₀ : ℝ}
    {D₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β₀ τ D₀}
    {W₀ : Comparison.Window l M}
    (src : ExactSource s E t b ε δ G)
    (mv : Move s₀ s R₀ K₀ t b ε δ E₀ E W₀) (hb : 0 < b) (same : s.r = s₀.r)

def FourthStep (s : Scale l m H) (E : Branch l M β₀ τ D)
    (t b ε δ : ℝ) (G : Field (fine l M) → ℂ) (L : JointLift l M) (O : First l M) : Prop :=
  ∀ {n : ℕ} {I U : Type} [Fintype I] [Nonempty I] [Fintype U],
    ∀ (F : Fin n → Series (AngleSlot (fine l M) ⊕ U)) (q : Fin n → Site (fine l M))
      (C : I → Set U) (q₀ : U → Point (fine l M) 1)
      (anchor : I → Site (fine l M)) {σ : ℝ} (hσ : 0 ≤ σ), σ ≤ rateOut s →
    (∀ x, demand hσ (inSite q₀) F q x ≤ quota s/2) →
    (∀ i, allowance hσ (inSite q₀) (rootInput F (tagSet _ C) i) (anchor i) s ≤ 1) →
    cut (unionAt (tagSet _ C) univ) (∑ j, F j) = 0 →
    ∃ Z, Whole (includeLow _ _) (tagged L U) (∑ j, F j) s E t b ε δ G Z ∧
      Incident (outSite q₀) hσ (tagSet _ C) anchor Z
        (rateBill hσ (inSite q₀) F (tagSet _ C) anchor s ε δ) ∧
      Fourth (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L U) F
        (tagSet _ C) (tagSet _ C) anchor s E t b ε δ O Z

include hb in
theorem fourth_of_lift {O : First l M} (s₁ : ExactFirst s E t b ε δ G O) {L : JointLift l M} (r : ReadsLift s E t b ε δ L)
    (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u)) :
    FourthStep s E t b ε δ G L O := by
  intro n I U _ _ _ F q C q₀ anchor σ hσ c loc small free
  exact fourth_step (outSite q₀) (includeLow _ _) (fun _ => rfl) c hσ
    (inSite q₀) (tagged L U) F q (tagSet _ C) (tagSet _ C) (tag_disjoint C)
    anchor s₁ (tagged_unit c hσ L q₀ r) (tagged_coordinated L C) loc small hb forms free

include hb src mv same in
theorem fourth_move :
    ∃ L O, ReadsLift s E t b ε δ L ∧ ExactFirst s E t b ε δ G O ∧
      FourthStep s E t b ε δ G L O := by
  obtain ⟨L,r⟩ := mv.coordinates (physical_disc src).1 hb same
  obtain ⟨O,first⟩ := choose_first src
  exact ⟨L,O,r,first,fourth_of_lift hb first r mv.returns.forms⟩

#print axioms fourth_of_lift
#print axioms fourth_move
end YMCS.Torus.WilsonLoop.Marked
