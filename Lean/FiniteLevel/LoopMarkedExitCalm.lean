import LoopMarkedExitRadial
/-!
# Reduction of the tilted response to a deterministic stationary defect test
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

open Combined.Axial
variable {D η : ℝ} {bad : Set (Field M)} {price : ℝ → ℝ}

def Calm (price : ℝ → ℝ) (bad : Set (Field M)) (η : ℝ) :=
  ∀ Y ∈ tube M t b, Y ∉ bad →
    ∃ (g : Frames M) (v : AngleSlot M → ℝ), ‖v‖ ≤ b ∧ expPoint t v = rotate g Y ∧
      price ‖v‖ + ‖stationary C π₁ v - 1‖ ≤ η

def calmPrice (bad : Set (Field M)) (η D : ℝ) (Y : Field M) :=
  η + bad.indicator (fun _ => Real.exp D + 1) Y

lemma major_of_calm (a : AngularBound C π₁ price D) (h : Calm C π₁ price bad η)
    (p : 0 ≤ η) :
    Major C π₁ (calmPrice bad η D) := by
  intro Y y
  by_cases b₁ : Y ∈ bad
  · obtain ⟨g,v,z,k⟩ := enter_iff.mp y
    have t : ‖v‖ ≤ b := by simpa using z
    obtain ⟨r,_,q⟩ := a v t
    refine ⟨g,v,t,k,r,(norm_sub_le _ _).trans ?_⟩
    rw [calmPrice,Set.indicator_of_mem b₁,norm_one]
    exact (add_le_add q le_rfl).trans (le_add_of_nonneg_left p)
  obtain ⟨g,v,z,k,h⟩ := h Y y b₁
  obtain ⟨r,q,_⟩ := a v z
  refine ⟨g,v,z,k,r,?_⟩
  rw [calmPrice,Set.indicator_of_notMem b₁,add_zero]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (stationary C π₁ v) _).trans
    ((add_le_add q le_rfl).trans h)

#print axioms Calm
#print axioms major_of_calm
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

