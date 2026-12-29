import LoopMarkedExitInput
/-!
# The added Gram subtraction has a perimeter over input coupling price at every step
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

open Combined.Axial
variable {Y : Field (fine l M) → ℂ} {V : (Field N → ℂ) → Field (fine l M) → ℂ}
    {W : Comparison.Window l M}
    (old : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i (fine l M) β Y V)
    (he : 0 < ε) (sq : β*ε^2 = l.val) (h : 0 ≤ heat τ ε)
    (move : Move s₀ s R K t b ε δ B E W)
    (read : Channel s B E Y b ε δ ξ Z μ₁ H₁ hσ)

def feePerLayer (s : Scale l m H) (δ β₀ w₁ : ℝ) (n : ℕ) :=
  (3/2:ℝ) * (n*rowFee s δ β₀ w₁)

theorem add_rate {P : Fin (i+1) → MatrixAt n}
    (c : Chain C w₁ (Plan.next old he sq h move read) (List.ofFn P)) (u : 0 < δ) :
    selfRate C (Plan.next old he sq h move read) ≤
      selfRate C old + feePerLayer s δ β₀ w₁ n := by
  have a := (c.content C _).2 (P 0) (List.mem_ofFn.mpr ⟨0,rfl⟩)
  rw [self_eq C _ (P:=P) ⟨w₁,c⟩ u]
  rw [List.ofFn_succ] at c
  obtain ⟨_,_,_,_,h₀,_,_,_,y⟩ := c
  have q := (List.cons.inj h₀).2
  rw [← q] at y
  rw [self_eq C old (P:=fun j => P j.succ) ⟨w₁,y⟩ u,fullRate,fullRate,
    Fin.sum_univ_succ,feePerLayer]
  have h : (∑ j, ∑ k, P 0 j k) ≤ n*rowFee s δ β₀ w₁ := by
    simpa using sum_le_sum (s:=univ) (fun j _ =>
      (sum_le_sum (s:=univ) (fun k _ => le_abs_self (P 0 j k))).trans (a.2 j))
  linarith only [h]

#print axioms feePerLayer
#print axioms add_rate
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

