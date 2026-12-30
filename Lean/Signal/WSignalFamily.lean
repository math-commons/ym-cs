import WSignalMaster
import WSignalRank
/-!
# Finite-rank detection with the actual inter-trace blocks on a common Wilson plan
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

lemma neutral (ker : ∀ j x y, Same (q l τ 0 N β₀) x y → current (V j) x = current (V j) y) :
    ∀ x y, Same (q l τ 0 N β₀) x y → source V a x = source V a y := by
  intro x y h
  simp only [source,LinearMap.sum_apply,LinearMap.smul_apply,fun j => ker j x y h]

variable {κ : Type} [Fintype κ] [DecidableEq κ]
    (B : κ → ι → Panel.Family N n)
    (G : κ → ι → ι → Fin i → MatrixAt (n+n))
    (x : κ → Fields N)

theorem demonstrate {S Q : ℝ} (d : 9 * Fintype.card (Site M) < Fintype.card κ)
    (p : 0 < δ) (u : 0 < β₀) (ht : 0 < τ) (hb : 0 ≤ b) (o : Supply π₁)
    (g : ∀ j x y, Realized ((B j x).combine (B j y)) π₁ (G j x y))
    (ker : ∀ j k y z, Same (q l τ 0 N β₀) y z → current (B j k) y = current (B j k) z)
    (e : ∀ j k, source (B j) a (x k) = if j=k then S else 0)
    (r : ∀ j, q l τ 0 N β₀ (x j) (x j) ≤ Q) :
    ∃ j, S^2 ≤ (Fintype.card κ:ℝ)^2 * (Q * average a (G j)) := by
  have t (j : κ) := ensemble_test π₁ (B j) a (G j) p u ht hb o (g j) (neutral _ a (ker j))
  exact forced π₁ (by rwa [terminal_rank]) x (fun j => source (B j) a)
    (fun j => average a (G j)) u ht hb e r (fun j => (t j).1) (fun j => (t j).2)

#print axioms neutral
#print axioms demonstrate
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
