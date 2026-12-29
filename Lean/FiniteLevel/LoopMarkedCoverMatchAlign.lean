import LoopMarkedCoverMatchUnique
/-!
# Identical physical slot pairs have identical Gram entries on a common plan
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

variable {o : ℕ} (D : Panel.Family N o) {w₂ : ℝ}
    {Y : List (MatrixAt n)} {Y' : List (MatrixAt o)}
    (a : Chain C w₁ π₁ Y) (b₁ : Chain D w₂ π₁ Y') (d₀ : 0 < δ)
    (j k : Fin n) (u v : Fin o)
    (same : (C.linear t b j).value = (D.linear t b u).value)
    (comp : (C.linear t b k).value = (D.linear t b v).value)

include a b₁ d₀ same comp in
theorem align :
    Y.map (fun R => R j k) = Y'.map (fun R => R u v) := by
  induction π₁ generalizing Y Y' with
  | start =>
    rw [show Y = [] from a,show Y' = [] from b₁]
    rfl
  | @next i M β ε A G B E J U W past he sq y move read ih =>
    obtain ⟨V₀,X,L,R,rfl,h,g,_,z⟩ := a
    obtain ⟨V₁,X',L',R',rfl,h',g',_,z'⟩ := b₁
    have c := equal_row he d₀ (g j) (g' u) (by rw [h,h',same])
    have d := equal_row he d₀ (g k) (g' v) (by rw [h,h',comp])
    rw [List.map_cons,List.map_cons,gram,gram,c,d,ih z z']

#print axioms align
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

