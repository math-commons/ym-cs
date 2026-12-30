import WSignalEnsemble
/-!
# Common rows match the actual inter-trace blocks even at contact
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

open PairSum (MatrixAt Realized volumePair mixed)
variable {ι : Type} [Fintype ι] {r : ℕ}
    (V : ι → Panel.Family N n) (e : Fin r ≃ ι × Fin n)
    (a : ι → ℝ)
    (P : Fin i → MatrixAt r)
    (D : ι → ι → Fin i → MatrixAt (n+n))

def joined (V : ι → Panel.Family N n) (e : Fin r ≃ ι × Fin n) : Panel.Family N r :=
  ⟨fun j => (V (e j).1).x (e j).2,fun j => (V (e j).1).dir (e j).2,silent _⟩

def weight (e : Fin r ≃ ι × Fin n) (a : ι → ℝ) (j : Fin r) := a (e j).1

def response (D : ι → ι → Fin i → MatrixAt (n+n)) (x y : ι) :=
  volumePair (mixed (n:=n) (o:=n) (D x y))

def average (a : ι → ℝ) (D : ι → ι → Fin i → MatrixAt (n+n)) :=
  ∑ x, ∑ y, a x * a y * response D x y

omit [Fintype ι] in
lemma cross_match (p : 0 < δ)
    (h : Realized (joined V e) π₁ P)
    (g : ∀ x y, Realized ((V x).combine (V y)) π₁ (D x y))
    (x y : ι) (u v : Fin n) (k : Fin i) :
    P k (e.symm (x,u)) (e.symm (y,v)) =
      D x y k (Fin.castAdd n u) (Fin.natAdd n v) := by
  apply PairSum.common _ π₁ _ h (g x y) p
  · simp only [Panel.Family.linear,Panel.Family.combine,joined,Fin.append_left,e.apply_symm_apply]
  simp only [Panel.Family.linear,Panel.Family.combine,joined,Fin.append_right,e.apply_symm_apply]

#print axioms response
#print axioms average
#print axioms cross_match
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
