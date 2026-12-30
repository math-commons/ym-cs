import WSignalBudget
/-!
# One valid zero-reading panel supplies each physical orientation separately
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
open scoped Matrix.Norms.L2Operator
open Matrix NormedSpace

open ScoreRows.Propagation.Assembly
open YMCS.Marked.XJ.Match.Compatible.LocalLift (SingleChart)
open LatticePaths
variable {l : ℕ+} {M N : Shape} {β₀ β τ t b ε δ ξ Z μ₁ H₁ : ℝ}
    {m H R K : ℝ} {s₀ s : Scale l m H}
    {σ : ℝ} {hσ : 0 ≤ σ} {k : ℤ}
    {A : Field (fine l M) → ℝ} {B : Branch l M β τ A}
    {i : ℕ} {G : Dens (fine l M)} {E : Branch l M β τ (candidate i t β A G)}
    {J : Field M → ℂ} {U : (Field N → ℂ) → Field M → ℂ}
    {w₁ B₀ : ℝ}
    {n : ℕ} (C : Panel.Family N n)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)


namespace Signal
open YMCS.Curvature.Block
open scoped RealInnerProductSpace

open PairSum (MatrixAt Chain)
variable (w : Fin n → ℝ) (f : Fields N →ₗ[ℝ] ℝ) (A : List (MatrixAt n))


def silent (n : ℕ) : Panel.Rule n where
  fn _ := 0
  unit := by simp
  add := by simp

def seed (x : Site N) (v : Dir) : Panel.Family N 1 :=
  ⟨fun _ => x,fun _ => v,silent _⟩

lemma seed_valid (x : Site N) (v : Dir) : (seed x v).valid := by
  intro G _
  rw [show (seed x v).mark G = 0 by
    funext W
    simp [Panel.Family.mark,Panel.Family.fn,seed,silent]]
  exact ⟨measurable_const,integrable_zero _ _ _,fun _ _ => rfl⟩

def Packed := ∃ W A, Chain C W π₁ A
def Supply (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U) :=
  ∀ x v, Packed (seed x v) π₁

lemma supply {d : ℕ+} (g : 0 ≤ w₁) (h : Ready s δ β)
    (o : PairSum.Available π₁ d 4 w₁) : Supply π₁ := by
  intro x v
  have y : Multiplicity (seed x v).origin (fun _ => 0) 4 := by
    intro j k
    have b : (hitsAxis (seed x v).origin (fun _ => 0) j k).card ≤ 1 := by
      simpa using card_le_univ (hitsAxis (seed x v).origin (fun _ => 0) j k)
    exact_mod_cast b.trans (show 1 ≤ 4 by decide)
  obtain ⟨V,T,K₁,X,q,_⟩ := o 1 _ (seed_valid x v) _ y
  obtain ⟨R,a⟩ := PairSum.extract _ π₁ _ h g q.2.1
  exact ⟨w₁,List.ofFn R,a.1⟩

#print axioms seed_valid
#print axioms supply
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
