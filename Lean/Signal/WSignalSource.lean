import WSignalFitted
/-!
# Neutral linear sources yield trial estimates on the actual Gram chain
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


def Reader (C : Panel.Family N n) (t b : ℝ) (w : Fin n → ℝ) (f : Fields N →ₗ[ℝ] ℝ) :=
  ∀ (V : ℝ → Field N) (x : Fields N) (u : Fin n → T),
    atIdentity V (vel (asSpace x)) →
    (∀ j, Jet (fun s => ((C.linear t b j).value (V s)).val) (Colour.lie (u j))) →
    f x = ∑ j, w j * u j 0

lemma capture (ht : 0 < τ) (hb : 0 ≤ b) (hd : 0 < δ)
    (ker : ∀ x y, Same (q l τ 0 N β₀) x y → f x = f y)
    (r : Reader C t b w f) : Captures C w f π₁ := by
  induction π₁ with
  | start => exact True.intro
  | @next i M β ε A G B E J U W past he sq p mv rd ih =>
    refine ⟨ih,?_⟩
    intro V Z₀ L a b u
    obtain ⟨y,z,e⟩ := transfer_back past ht hb (high_velocity Z₀ u ε)
    rw [← ker _ _ e,combine_read]
    refine r _ _ (fun j => ε • (L j).p u.ofLp) z (fun j => ?_)
    have d := fitted (b j) he hd u.ofLp
    rw [a j] at d
    exact d

lemma test (ht : 0 < τ) (hb : 0 ≤ b) (hd : 0 < δ)
    (ker : ∀ x y, Same (q l τ 0 N β₀) x y → f x = f y)
    (r : Reader C t b w f) (g : Chain C w₁ π₁ A) :
    Trial π₁ f (charge w A) :=
  trial_of_match C π₁ w f A ht hb ker (capture C π₁ w f ht hb hd ker r) g

#print axioms Reader
#print axioms capture
#print axioms test
end Signal
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
