import LoopMarkedCoverBoxResponse
/-!
# Simultaneity over every side, origin and transverse placement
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

def Squares (d : ℕ+) (w₁ : ℝ) :=
  ∀ (x y : Site N) (j q z : Axis) (a : ℕ),
    j ≠ q → 0 < a → 2*a ≤ (N j).val → 2*a ≤ (N q).val → z ≠ j → z ≠ q →
    ∀ α : ℝ, 0 < α → α ≤ σ * ((y z-x z).valMinAbs.natAbs:ℝ) / (l.val:ℝ)^i →
    ∃ u, Triplet (Panel.single (squareLoop x j q a)) π₁
      (Panel.single (squareLoop y j q a)) circle circle u d w₁ (creditAt σ α)

def Lines (d : ℕ+) (w₁ : ℝ) :=
  ∀ (x y : Site N) (j z : Axis), z ≠ j → ∀ α : ℝ,
    0 < α → α ≤ σ * ((y z-x z).valMinAbs.natAbs:ℝ) / (l.val:ℝ)^i →
    ∃ u, Triplet (Panel.single (wind x j)) π₁
      (Panel.single (wind y j)) circle circle u d w₁ (creditAt σ α)

def Tests (d : ℕ+) (w₁ : ℝ) :=
  Squares π₁ d w₁ ∧ Lines π₁ d w₁

def Range (s : Scale l m H) (δ w₁ β σ : ℝ) (d : ℕ+) (i : ℕ) :=
  Ready s δ β ∧ Room s δ w₁ β d (σ/2) (offset (2*σ) (σ/2) σ) 4 i ∧
  Room s δ w₁ β d σ (offset 0 σ σ) 2 i

theorem tests (h : Range s δ w₁ β σ d i) (p : 0 < σ)
    (g : 0 ≤ w₁) (po : 0 < b) (hb : b ≤ 1) (lrg : 2 ≤ l.val)
    (out : Available π₁ d 4 w₁) : Tests π₁ d w₁ := by
  have a : Available π₁ d 2 w₁ := by
    intro r _ C c u y
    exact out _ C c u fun j x => (y j x).trans (by norm_num)
  constructor
  · intro x y j q z t df t₀ hj hq sj sq α e₁ sep
    exact square_triple π₁ x y j q z t df t₀ hj hq sj sq p e₁ sep
      h.1 g po hb lrg h.2.1 out
  intro x y j z e α t₀ sep
  exact wind_triple π₁ x y j z e p t₀ sep h.1 g po hb lrg h.2.2 a

#print axioms Tests
#print axioms Range
#print axioms tests
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

