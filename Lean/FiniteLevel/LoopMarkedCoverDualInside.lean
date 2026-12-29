import LoopMarkedCoverCircleOnce
/-!
# Transport of complete claims to a block of a product
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball.Slot
open YMCS.Triple YMCS.Torus.Vacuum
open Cells Slice Slice.Continuation Comparison Prediction
open YMCS.MeanSeries YMCS.Ward.Path
open ScoreRows.Propagation ScoreRows.Propagation.Assembly.Moving
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open YMCS.SpatialCost YMCS.Evaluation YMCS.RowSubstitution
open Stable
open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
open YMCS.AbsoluteComposition YMCS.Occurrence YMCS.AbsoluteSeries
open Stable
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace PairSum
open Panel
open Ink (slot)
variable {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*n) × Fin d.val)

variable {o : ℕ} (D : Panel.Family N o) {μ κ α : ℝ}
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (z : ∀ j k : Fin o, Choice D.rule j k)
    (sp : Reach C w σ μ κ) (sq : Reach D z σ μ κ)
    (cw : ∀ j k, (w j k).claimed) (cz : ∀ j k, (z j k).claimed)
    (bound : μ ≤ σ) (ok : 0 ≤ κ)

lemma origin_left (j : Fin n) : (C.combine D).origin (Fin.castAdd o j) = C.origin j := by
  simp [Family.combine,Family.origin]

lemma origin_right (j : Fin o) : (C.combine D).origin (Fin.natAdd n j) = D.origin j := by
  simp [Family.combine,Family.origin]

def Interior (σ μ κ : ℝ) (j k : Fin n) :=
  ∃ y : Choice C.rule j k, y.claimed ∧ ∀ x ∈ y.hull,
    μ*gap (C.origin x) (C.origin j) ≤ κ + σ*gap (C.origin j) (C.origin k)

include sp cw in
lemma left_side (j k : Fin n) :
    Interior (C.combine D) σ μ κ (Fin.castAdd o j) (Fin.castAdd o k) := by
  let q := w j k
  have am := q.arc (cw j k)
  refine ⟨interval _ _ _ (q.hull.image (Fin.castAdd o)) (mem_image_of_mem _ q.left)
    (mem_image_of_mem _ q.right) (fun r => Arc.low _ _ _ _ D.rule
      (am (fun h => r (congrArg _ h)))),trivial,?_⟩
  intro x hx
  obtain ⟨u,g,rfl⟩ := mem_image.mp hx
  rw [origin_left,origin_left,origin_left]
  exact sp.2 _ _ _ g

include sq cz in
lemma right_side (j k : Fin o) :
    Interior (C.combine D) σ μ κ (Fin.natAdd n j) (Fin.natAdd n k) := by
  let q := z j k
  have am := q.arc (cz j k)
  refine ⟨interval _ _ _ (q.hull.image (Fin.natAdd n)) (mem_image_of_mem _ q.left)
    (mem_image_of_mem _ q.right) (fun r => Arc.high _ _ _ _ C.rule
      (am (fun h => r (congrArg _ h)))),trivial,?_⟩
  intro x hx
  obtain ⟨u,g,rfl⟩ := mem_image.mp hx
  rw [origin_right,origin_right,origin_right]
  exact sq.2 _ _ _ g

#print axioms origin_left
#print axioms origin_right
#print axioms left_side
#print axioms right_side
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

