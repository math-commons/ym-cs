import LoopMarkedCoverInput
/-!
# Actual cyclic clearing choices for every ordered pair of a trace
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

def span (n a b : ℕ) : ℕ := min ((a-b)+(b-a)) (n-((a-b)+(b-a)))

def nearHull (i j : Fin n) : Finset (Fin n) :=
  univ.filter (fun k => span n k.val i.val ≤ span n i.val j.val)

lemma circle_arc (i j : Fin n) (g : i ≠ j) :
    Arc (Panel.ordinary n) i j (nearHull i j) := by
  rcases lt_or_gt_of_ne g with c|c
  · by_cases y : 2*(j.val-i.val) ≤ n
    · apply (straight i j c).extend
      intro k h
      simp only [nearHull,mem_filter,mem_univ,true_and,span]
      rw [mem_Icc] at h
      omega
    apply (wrapped i j c).extend
    intro k h
    simp only [nearHull,mem_filter,mem_univ,true_and,span]
    simp only [mem_union,mem_Iic,mem_Ici] at h
    omega
  apply Arc.reverse j i _ _ g.symm
  by_cases y : 2*(i.val-j.val) ≤ n
  · apply (straight j i c).extend
    intro k h
    simp only [nearHull,mem_filter,mem_univ,true_and,span]
    rw [mem_Icc] at h
    omega
  apply (wrapped j i c).extend
  intro k h
  simp only [nearHull,mem_filter,mem_univ,true_and,span]
  simp only [mem_union,mem_Iic,mem_Ici] at h
  omega

def circle (i j : Fin n) : Choice (Panel.ordinary n) i j where
  hull := nearHull i j
  left := by simp [nearHull,span]
  right := by simp only [nearHull,mem_filter,mem_univ,true_and,span]; omega
  claimed := True
  arc := fun _ => circle_arc i j

#print axioms circle_arc
#print axioms circle
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

