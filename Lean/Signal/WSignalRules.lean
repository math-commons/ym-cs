import WSignalEnvelope
import WSignalLeading
/-!
# Ordinary two-trace coefficients in the matched panel rule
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

open PairSum
variable (D : Panel.Family N n) {P : Fin i → MatrixAt (n+n)}
    {r : ℕ} {d : ℕ+} (e : Fin r ≃ Fin (4*(n+n)) × Fin d.val)
    (w : ∀ j k, Choice (C.combine D).rule j k) (wt : Within (n:=n) (o:=n) w)
    (ordinary : (C.combine D).rule = twins n n)

include wt ordinary in
lemma ordinary_exchange (P : Fin i → MatrixAt (n+n)) : Orthogonal (C.combine D).rule w e P := by
  have g {p : Panel.Rule (n+n)} (w : ∀ j k, Choice p j k) (u : Within (n:=n) (o:=n) w)
      (b : p = twins n n) : Orthogonal p w e P := by
    subst p
    exact traces_orthogonal w e P u
  exact g _ wt ordinary

include wt ordinary in
lemma ordinary_bound {L : ℝ} (h : ∀ u, symmetric (P u) ∧ ∀ j, ∑ v, |P u j v| ≤ L) :
    |volumePair (PairSum.mixed (n:=n) (o:=n) P)| ≤ crossSum (C.combine D).rule P w / 2 := by
  have g {p : Panel.Rule (n+n)} (w : ∀ j k, Choice p j k) (u : Within (n:=n) (o:=n) w)
      (b : p = twins n n) :
      |volumePair (PairSum.mixed (n:=n) (o:=n) P)| ≤ crossSum p P w / 2 := by
    subst p
    exact gram_bound _ w u (fun v => (h v).1)
  exact g _ wt ordinary

include wt ordinary in
lemma ordinary_price {L : ℝ} (u : 0 ≤ L)
    (h : ∀ v, symmetric (P v) ∧ ∀ j, ∑ k, |P v j k| ≤ L)
    {a : ℂ} {E₀ : ℝ} (b : ‖a - (1 + exchangeSecond e (C.combine D).rule P w)‖ ≤ E₀) :
    ‖a - main (volumePair (PairSum.mixed (n:=n) (o:=n) P))‖ ≤
    E₀ + 3/2 * (crossSum (C.combine D).rule P w * (i * L)) := by
  have g {p : Panel.Rule (n+n)} (w : ∀ j k, Choice p j k) (t : Within (n:=n) (o:=n) w)
      (x : p = twins n n) (b : ‖a - (1 + exchangeSecond e p P w)‖ ≤ E₀) :
      ‖a - main (volumePair (PairSum.mixed (n:=n) (o:=n) P))‖ ≤
      E₀ + 3/2 * (crossSum p P w * (i * L)) := by
    subst p
    exact PairSum.leading _ _ _ t u h b
  exact g _ wt ordinary b

include ordinary in
lemma ordinary_id : (C.combine D).rule.fn 1 = 1 := by
  rw [ordinary]
  change (Matrix.trace (word (1 : Fin n → Block)) / 2) * (Matrix.trace (word (1 : Fin n → Block)) / 2) = 1
  rw [word_one]
  norm_num [Matrix.trace,Color,Fin.sum_univ_two]

#print axioms ordinary_price
#print axioms ordinary_id
#print axioms ordinary_exchange
#print axioms ordinary_bound
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
