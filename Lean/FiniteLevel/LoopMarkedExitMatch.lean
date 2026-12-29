import LoopMarkedExitSupply
/-!
# One common subtraction pays the first failure at every prefix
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

variable {μ κ : ℝ} {ub : Fin n → Axis}
    (a : Ready s δ β) (g : 0 ≤ w₁)
    (po : 0 < b) (hb : b ≤ 1)
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (mu : 0 < μ) (lrg : 2 ≤ l.val)
    (multi : Multiplicity C.origin ub B₀) (b₀ : 0 ≤ B₀)
    (arc : Reach C w σ μ κ) (all : ∀ j k, (w j k).claimed)
    (ok : C.valid) {I : ℕ}

    (pool : ∀ γ : ℝ, β ≤ γ → ∀ j : ℕ, I ≤ j →
      Room s δ w₁ γ d μ (offset κ μ σ) B₀ j)

include a g po hb mu lrg multi b₀ arc all ok pool in
theorem matching (time : 1 ≤ β) (give : Supplied C e w₁ π₁) :
    matched C (feePerLayer s δ β₀ w₁ n) (uniformBill n s δ w₁ β₀ d μ κ B₀ σ I) π₁ ∧
    CoversRatio C π₁ (Real.exp (uniformBill n s δ w₁ β₀ d μ κ B₀ σ I - selfRate C π₁)) := by
  induction π₁ with
  | start adm =>
    refine ⟨True.intro,covers_bare C adm ?_⟩
    rw [zero_rate,sub_zero]
    exact Real.one_le_exp (le_max_left _ _)
  | @next j M β ε A G B E J U W old he sq h move read ih =>
    obtain ⟨b,y⟩ := give
    have k := next_paid time
    have oldpool := fun γ (x : β ≤ γ) => pool γ (k.trans x)
    obtain ⟨v,cover⟩ := ih a.prev oldpool (time.trans k) b
    refine ⟨⟨v,cover,?_⟩,
      universal_cover C _ e a g po hb w mu lrg multi b₀ arc all ok
        (pool _ le_rfl _ ) y time (Nat.succ_pos _)⟩
    obtain ⟨_,_,_,_,f,_⟩ := y
    obtain ⟨P,z⟩ := extract C (Plan.next old he sq h move read) e a g f.2.1
    exact add_rate C old he sq h move read z.1 a.cut

#print axioms matching
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

