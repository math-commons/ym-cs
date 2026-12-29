import LoopMarkedExitCover
/-!
# Prefix-output inventory and the unconditional start reading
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

def Supplied (w₁ : ℝ) : ∀ {i M β J U},
    Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U → Prop
  | _,_,_,_,_,.start _ => True
  | _,_,_,_,_,.next old he sq h move read =>
    Supplied w₁ old ∧ Panel.Output C (Plan.next old he sq h move read) e w₁

lemma zero_rate (adm : Slice.Admitted (Laws.start N β₀ k).a) :
    selfRate C
      (Plan.start (s₀:=s₀) (s:=s) (R:=R) (K:=K) (t:=t) (c:=b) (τ:=τ)
        (δ:=δ) (ξ:=ξ) (Z:=Z) (μ₁:=μ₁) (H₁:=H₁) (hσ:=hσ) adm) = 0 := by
  rw [selfRate]
  split
  · simp [fullRate]
  rfl

lemma next_paid {T : ℝ} (h : 1 ≤ T / l.val) : T/l.val ≤ T := by
  have a : 0 < (l.val : ℝ) := by positivity
  have b : 1 ≤ (l.val : ℝ) := by exact_mod_cast l.pos
  have c := (le_div_iff₀ a).mp h
  exact div_le_self (by linarith) b

#print axioms Supplied
#print axioms zero_rate
#print axioms next_paid
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

