import WSignalWindow
/-!
# Every finite weighted average uses the single auxiliary covariance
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

lemma reflow (f : Fin r → ℝ) :
    ∑ j, f j = ∑ x, ∑ u, f (e.symm (x,u)) := by
  rw [← e.symm.sum_comp f,Fintype.sum_prod_type]

lemma peel (f : Fin i → Fin r → Fin r → ℝ) :
    ∑ k, ∑ u, ∑ v, f k u v = ∑ u, ∑ v, ∑ k, f k u v := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

lemma coherent (p : 0 < δ)
    (h : Realized (joined V e) π₁ P)
    (g : ∀ x y, Realized ((V x).combine (V y)) π₁ (D x y)) :
    charge (weight e a) (List.ofFn P) = average a D := by
  rw [charge,List.map_ofFn,List.sum_ofFn]
  simp only [Function.comp_apply,collected]
  rw [peel,reflow e,average]
  apply sum_congr rfl
  intro x _
  have k (u : Fin n) := reflow e (fun j => ∑ l, weight e a (e.symm (x,u)) *
    weight e a j * P l (e.symm (x,u)) j)
  simp_rw [k]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  simp only [response,volumePair,PairSum.mixed,weight,e.apply_symm_apply,mul_sum,
    cross_match π₁ V e P D p h g]

#print axioms reflow
#print axioms coherent
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
