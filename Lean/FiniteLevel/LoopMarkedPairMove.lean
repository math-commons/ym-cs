import LoopMarkedPairJoint

/-!
# One physical lift with simultaneous two-slot and inherited estimates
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

def PairedStep (s : Scale l m H) (E : Branch l M β₀ τ D)
    (t b ε δ : ℝ) (G : Field (fine l M) → ℂ) (L : JointLift l M) (O : First l M) : Prop :=
  ∀ {n j : ℕ} {I U : Type} [Fintype I] [Nonempty I] [Fintype U],
    ∀ (F : Fin n → Series (AngleSlot (fine l M) ⊕ U)) (q : Fin n → Site (fine l M))
      (H₁ : Fin j → Series (AngleSlot (fine l M) ⊕ U)) (q₁ : Fin j → Site (fine l M))
      (C : I → Set U) (q₀ : U → Point (fine l M) 1)
      (anchor : I → Site (fine l M)) (y : ℝ) {σ : ℝ} (hσ : 0 ≤ σ), σ ≤ rateOut s →
    (∀ x, demand hσ (inSite q₀) F q x + demand hσ (inSite q₀) H₁ q₁ x ≤ quota s/4) →
    0 ≤ y → y ≤ 1 →
    (∀ i, 2 * augmentedPrice hσ (inSite q₀) F (tagSet _ C) anchor H₁ s i ≤ 1) →
    cut (unionAt (tagSet _ C) univ) (∑ j, F j) = 0 →
    cut (unionAt (tagSet _ C) univ) (∑ i, H₁ i) = 0 →
    ∃ Z, Whole (includeLow _ _) (tagged L U) ((∑ i, F i) + y • ∑ i, H₁ i) s E t b ε δ G Z ∧
      Incident (outSite q₀) hσ (tagSet _ C) anchor Z
        (rateBill hσ (inSite q₀) (families F H₁ y) (tagSet _ C) anchor s ε δ) ∧
      Near (outSite q₀) (includeLow _ _) hσ (inSite q₀) (tagged L U) F
        (tagSet _ C) (tagSet _ C) anchor H₁ y s E t b ε δ O Z ∧
      Pairs (outSite q₀) hσ (inSite q₀) (families F H₁ y)
        (tagSet _ C) (tagSet _ C) anchor s ε δ Z

include hb in
theorem paired_of_lift {O : First l M} (s₁ : ExactFirst s E t b ε δ G O) {L : JointLift l M} (r : ReadsLift s E t b ε δ L)
    (forms : ∀ u, ‖u‖ ≤ b → Nonempty (CoreForm E t u)) :
    PairedStep s E t b ε δ G L O := by
  intro n j I U _ _ _ F q H₁ q₁ C q₀ anchor y σ hσ c loc hy ty small f g
  exact joint_pair (outSite q₀) (includeLow _ _) (fun _ => rfl) c hσ
    (inSite q₀) (tagged L U) F q (tagSet _ C) (tagSet _ C) (tag_disjoint C)
    anchor (tagged_unit c hσ L q₀ r) (tagged_coordinated L C) hb forms H₁ q₁ y
    s₁ loc hy ty small f g

include hb src mv same in
theorem paired_move :
    ∃ L O, ReadsLift s E t b ε δ L ∧ ExactFirst s E t b ε δ G O ∧
      PairedStep s E t b ε δ G L O := by
  obtain ⟨L,r⟩ := mv.coordinates (physical_disc src).1 hb same
  obtain ⟨O,first⟩ := choose_first src
  exact ⟨L,O,r,first,paired_of_lift hb first r mv.returns.forms⟩

#print axioms paired_of_lift
#print axioms paired_move
end YMCS.Torus.WilsonLoop.Marked
