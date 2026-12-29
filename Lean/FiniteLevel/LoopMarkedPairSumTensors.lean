import LoopMarkedPairSumChain
/-!
# Every retained central leading series is a sum of actual Gram polynomials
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

variable {V : Fin n → Chart M t b} {T K₁ : Series (Var M r)}
    {X : Fin r → Series (Fin r)} (a : Ready s δ β) (g : 0 ≤ w₁)
    (h : Panel.path C e w₁ π₁ V T K₁ X)

include a g h in
theorem tensors :
    (∀ j, (V j).value = (C.linear t b j).value ∘ π₁.back) ∧
    ∃ A : List (MatrixAt n), Chain C w₁ π₁ A ∧
      Ink.assemble X = (A.map (polynomial (Panel.labels e))).sum := by
  induction π₁ generalizing X with
  | start adm =>
    obtain ⟨u,_,_,y⟩ := h
    rw [u,y]
    exact ⟨fun _ => rfl,[],rfl,assemble_zero r⟩
  | @next j M β ε A G B E J U W past he sq y move read ih =>
    obtain ⟨V₀,T₀,K₀,X₀,old,_,_,stage,R₀,L,Y,st,fits,_,_,bound,ch,sv,_,_,x⟩ := h
    obtain ⟨k,D,q,eq⟩ := ih a.prev old
    have d := gram_row L e (Panel.sites C past) hσ Y bound ch
    have f : Row σ (Panel.sites C past) (gram L) (rowFee s δ β₀ w₁) :=
      fun i => (d i).trans (row_charge past a sq g)
    refine ⟨?_,gram L :: D,⟨V₀,R₀,L,D,rfl,k,fits,f,q⟩,?_⟩
    · rw [sv]
      intro i
      change (V₀ i).value ∘ stage.field = _
      rw [st,k i]
      rfl
    rw [x,assemble_add,physical,eq,List.map_cons,List.sum_cons,add_comm]

#print axioms tensors
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

