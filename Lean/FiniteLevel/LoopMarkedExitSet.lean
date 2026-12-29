import LoopMarkedExitCalm
/-!
# Only the unmarked variation of the exceptional set enters the terminal estimate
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

def badMass (bad : Set (Field M)) (J : Field M → ℂ) :=
  ∫ Y in bad, ‖J Y‖ ∂prior M

include π₁ in
lemma price_set (D : ℝ) (p : 0 ≤ η) (h : MeasurableSet bad) :
    Affordable t b J (calmPrice bad η D) ∧
    terminalCost t b J (calmPrice bad η D) ≤
      η * (∫ Y, ‖J Y‖ ∂prior M) + (Real.exp D + 1) * badMass bad J := by
  have r := (invariant π₁).int.norm
  let f := fun Y => calmPrice bad η D Y * ‖J Y‖
  have eq : f = (fun Y => η * ‖J Y‖) +
      (fun Y => (Real.exp D + 1) * bad.indicator (fun X => ‖J X‖) Y) := by
    funext Y
    by_cases u : Y ∈ bad <;> simp [f,calmPrice,u,add_mul]
  have a := r.const_mul η
  have c := (r.indicator h).const_mul (Real.exp D + 1)
  have e : Integrable f (prior M) := by rw [eq]; exact a.add c
  refine ⟨e.integrableOn,?_⟩
  change (∫ Y in tube M t b, f Y ∂prior M) ≤ _
  rw [← integral_indicator (tube_visible _ _ _)]
  refine (integral_mono (e.indicator (tube_visible _ _ _)) e ?_).trans ?_
  · intro Y
    by_cases z : Y ∈ tube M t b
    · exact (Set.indicator_of_mem z _).le
    rw [Set.indicator_of_notMem z]
    by_cases u : Y ∈ bad <;> simp only [f,calmPrice,Set.indicator,u,if_true,if_false] <;>
      positivity
  apply le_of_eq
  simp only [eq,Pi.add_apply]
  rw [integral_add a c,integral_const_mul,integral_const_mul,integral_indicator h,badMass]

#print axioms price_set
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

