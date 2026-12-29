import LoopMarkedPairSumDiscount
/-!
# Chronological indexing of the physical stock and explicit coefficient matching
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

lemma index_list {Y : Type} (Q : List Y) {i : ℕ} (x : Q.length = i) :
    ∃ R : Fin i → Y, List.ofFn R = Q := by
  subst i
  exact ⟨Q.get,List.ofFn_get Q⟩

def Exact (w₁ : ℝ) (X : Fin r → Series (Fin r)) (R : Fin i → MatrixAt n) :=
  Chain C w₁ π₁ (List.ofFn R) ∧
  Ink.assemble X = ∑ u, polynomial (Panel.labels e) (R u)

include a g h in
theorem extract : ∃ R : Fin i → MatrixAt n, Exact C π₁ e w₁ X R := by
  obtain ⟨_,A,u,v⟩ := tensors C π₁ e a g h
  obtain ⟨R,t⟩ := index_list A (u.content C π₁).1
  refine ⟨R,by rw [t];exact u,?_⟩
  rw [v,← t,List.map_ofFn,List.sum_ofFn]
  rfl

lemma Exact.rows {R : Fin i → MatrixAt n}
    (y : Exact C π₁ e w₁ X R) (u : Fin i) :
    symmetric (R u) ∧ ∀ j, ∑ k, |R u j k| ≤ rowFee s δ β₀ w₁ := by
  exact (y.1.content C π₁).2 _ (List.mem_ofFn.mpr ⟨u,rfl⟩)

#print axioms Exact
#print axioms extract
#print axioms Exact.rows
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

