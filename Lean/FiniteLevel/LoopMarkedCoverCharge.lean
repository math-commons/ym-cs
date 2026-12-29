import LoopMarkedCoverList
/-!
# A uniform time-weighted hull bound on the entire signed physical Gram chain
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

variable (w : ∀ j k : Fin n, Choice C.rule j k)
    {μ κ a₀ : ℝ} {ub : Fin n → Axis}
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (y₀ : 0 ≤ rowFee s δ β₀ w₁)
variable {Y : List (MatrixAt n)}
    (geo : Geometry C w μ κ π₁ a₀)
    (built : Chain C w₁ π₁ Y)

include geo built mu lrg multi b₀ y₀ in
theorem Chain.charges (x : Fin n) :
    load C.rule w x Y ≤ unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i ∧
    weightedLoad C.rule w x Y ≤ 3*unitBound l μ κ B₀ (rowFee s δ β₀ w₁) i := by
  induction π₁ generalizing Y a₀ with
  | start =>
    rw [show Y = [] from built,load,weightedLoad]
    have c := constant_nn b₀ l μ κ
    unfold unitBound
    constructor <;> positivity
  | @next j M β ε A G B E J U W past he sq y move read ih =>
    obtain ⟨_,_,L,D,h,_,_,q,x₁⟩ := built
    have g := one_step C w mu multi b₀ y₀ past geo.2.1 q x
    have k := doubles (μ:=μ) (κ:=κ) y₀ lrg b₀ j
    obtain ⟨v,z⟩ := ih geo.1 x₁
    rw [h,load,weightedLoad]
    constructor <;> linarith only [g,k,v,z]

include geo built y₀ in
theorem Chain.leak :
    leakage C.rule w Y ≤ 2*n*Real.exp (-a₀)*rowFee s δ β₀ w₁ := by
  induction π₁ generalizing Y a₀ with
  | start =>
    rw [show Y = [] from built,leakage]
    positivity
  | @next j M β ε A G B E J U W past he sq y move read ih =>
    obtain ⟨_,_,L,D,h,_,_,q,x₁⟩ := built
    have g := far_cost _ _ _ _ q geo.2.2
    have k := mul_le_mul_of_nonneg_right (discount_next a₀)
      (mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) y₀)
    have y := ih geo.1 x₁
    rw [h,leakage]
    linarith only [g,k,y]

#print axioms Chain.charges
#print axioms Chain.leak
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

