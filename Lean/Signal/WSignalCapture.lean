import WSignalCombine
/-!
# Pairing a fine source with the actual high increments at each recorded step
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

def Captures (C : Panel.Family N n) (w : Fin n → ℝ) (f : Fields N →ₗ[ℝ] ℝ) : ∀ {i M β J U}, Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → Prop
  | _,_,_,_,_, .start _ => True
  | _,_,_,_,_, .next (M:=M) (E:=E) (ε:=ε) past .. =>
      Captures C w f past ∧ ∀ (V : Fin n → Chart (fine l M) t b) (Z₀ : CoreForm E t 0)
        (U : Fin n → Model l M ε δ),
        (∀ j, (V j).value = (C.linear t b j).value ∘ past.back) →
        (∀ j, Chart.Fits Z₀ (V j) (U j)) →
        ∀ u, f (ladder past (offsetAt Z₀ ε u)) = ⟪combineRows U w,u⟫

def charge (w : Fin n → ℝ) (A : List (MatrixAt n)) := (A.map (collected w)).sum

lemma charge_cons (L : Fin n → Model l M ε δ) :
    charge w (PairSum.gram L :: A) = charge w A + ‖combineRows L w‖^2 := by
  rw [combine_pair,charge,charge,List.map_cons,List.sum_cons,add_comm]

lemma charge_positive (p : Chain C w₁ π₁ A) : 0 ≤ charge w A := by
  induction π₁ generalizing A with
  | start => rw [show A = [] from p]; exact le_rfl
  | next _ _ _ _ _ _ ih =>
    obtain ⟨_,_,L,A,rfl,_,_,_,v⟩ := p
    rw [charge_cons]
    exact add_nonneg (ih _ v) (sq_nonneg _)

#print axioms Captures
#print axioms charge_cons
#print axioms charge_positive
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
