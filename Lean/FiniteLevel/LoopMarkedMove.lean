import LoopMarkedCommon

/-!
# All marked lists on one retained physical Move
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

def MarkedStep (s : Scale l m H) (E : Branch l M β₀ τ D)
    (t b ε δ : ℝ) (G : Field (fine l M) → ℂ) (L : JointLift l M) : Prop :=
  ∀ {n : ℕ} {I U : Type} [Fintype I] [Nonempty I] [Fintype U],
    ∀ (F : Fin n → Series (AngleSlot (fine l M) ⊕ U)) (q : Fin n → Site (fine l M))
      (C : I → Set U) (q₀ : U → Point (fine l M) 1)
      (anchor : I → Site (fine l M)) {σ : ℝ} (hσ : 0 ≤ σ), σ ≤ rateOut s →
    (∀ x, demand hσ (inSite q₀) F q x ≤ quota s/2) →
    (∀ i, allowance hσ (inSite q₀) (rootInput F (tagSet _ C) i) (anchor i) s ≤ 1) →
    cut (unionAt (tagSet _ C) univ) (∑ j, F j) = 0 →
    ∃ Z, Whole (includeLow _ _) (tagged L U) (∑ j, F j) s E t b ε δ G Z ∧
      Incident (outSite q₀) hσ (tagSet _ C) anchor Z
        (rateBill hσ (inSite q₀) F (tagSet _ C) anchor s ε δ)

include hb src in
theorem step_of_lift {L : JointLift l M} (r : ReadsLift s E t b ε δ L)
    (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u)) :
    MarkedStep s E t b ε δ G L := by
  intro n I U _ _ _ F q C q₀ anchor σ hσ c loc small free
  exact direct_step (outSite q₀) (includeLow _ _) (fun _ => rfl) c hσ
    (inSite q₀) (tagged L U) F q (tagSet _ C) (tagSet _ C) (tag_disjoint C)
    anchor src (tagged_unit c hσ L q₀ r) (tagged_coordinated L C) loc small hb forms free

include hb src mv same in
theorem marked_move :
    ∃ L, ReadsLift s E t b ε δ L ∧ MarkedStep s E t b ε δ G L := by
  obtain ⟨L,r⟩ := mv.coordinates (physical_disc src).1 hb same
  exact ⟨L,r,step_of_lift src hb r mv.returns.forms⟩

#print axioms step_of_lift
#print axioms marked_move
end YMCS.Torus.WilsonLoop.Marked
