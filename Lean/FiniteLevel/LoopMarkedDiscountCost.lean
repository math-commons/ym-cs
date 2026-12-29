import LoopMarkedDiscountTerm
/-!
# Contract the part depending on angles without loss for unchanged coordinates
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
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
    {m H : ℝ} {s : Scale l m H} {G : Field (fine l M) → ℂ}
    {O : First l M} (src : ExactFirst s E t b ε δ G O)
    {n : ℕ} {J : Type} {x : J → ℂ} (hx : disk x)
    {L : JointLift l M} {ξ : ℝ} {D : AngleSlot (fine l M) → Series (AngleSlot M)}
    {P : Assembly.Smoothing.MatrixData.Potential l M}
    (row : FixedRows s E t b ε δ ξ D P L) (hb : 0 < b)
    (W : CoreForm E t 0)
namespace Discount
variable {X Y Z I : Type} [PseudoMetricSpace Y] [Finite Y] [PseudoMetricSpace Z] [Finite Z]
    (p : J → Y) {r : ℝ} (hr : 0 ≤ r) (q : X → Z) {μ γ : ℝ} (hm : 0 ≤ μ)
    (U : Set Z) (π : Z → Y) (F : Series X) (T : X → Series J)
    (A : Set X)
    (hπ : ∀ x y, r * dist (π x) (π y) ≤ μ * dist x y)
    (ht : ∀ i, cost (w p hr {π (q i)}) (T i) ≤ 1)
    (low : ∀ i ∈ A, cost (w p hr {π (q i)}) (T i) ≤ γ)
    (off : cut A F = 0) (hg : 0 ≤ γ)

include hπ ht low off hg in
theorem cost_subst :
    cost (w p hr (π '' U)) (subst F T) ≤ cost (w q hm U) F * γ := by
  have u := (AbsoluteComposition.controls p hr Set.univ (π ∘ q) F T
    (fun _ => Set.mem_univ _) ht).1
  exact sumLimit _ u.hasSum ((SpatialCost.converges (w q hm U) F).hasSum.mul_right γ)
    (fun _ => mul_nonneg (mul_nonneg (SpatialCost.pos _ _) (norm_nonneg _)) hg)
    (piece p hr q hm U π F T A hπ ht low off)

#print axioms cost_subst
end Discount

variable {σ : ℝ} (hσ : 0 ≤ σ) (q : Fin n → Site (fine l M))

def Quarter (hσ : 0 ≤ σ) (D : AngleSlot (fine l M) → Series (AngleSlot M)) : Prop :=
  ∀ j, cost (YMCS.Descent.Chart.weight hσ j.1.1) (D j) ≤ 1/4

def target (q : Fin n → Site (fine l M)) :=
  TwoFields.whereAt (outSite (locate ∘ q))

def rowPrice (hσ : 0 ≤ σ) (q : Fin n → Site (fine l M)) (i : Var (fine l M) n) :=
  w (target q) hσ {Ward.Path.resize (1/l.val) (inSite (locate ∘ q) i)}

theorem static_low (h : Quarter hσ D) (i : Var (fine l M) n) (g : i ∈ angular _ _) :
    cost (rowPrice hσ q i) (static n D i) ≤ 1/4 := by
  obtain ⟨j,rfl⟩ := g
  exact (rename_price (includeLow (AngleSlot M) (Fin n)) (D j)
    (fun k => target q (.inl k)) (target q) (fun _ => rfl) hσ {scaledSite l j.1.1}).trans (h j)

theorem static_unit (h : Quarter hσ D) (i : Var (fine l M) n) :
    cost (rowPrice hσ q i) (static n D i) ≤ 1 := by
  cases i with
  | inl j => exact (static_low hσ q h _ ⟨j,rfl⟩).trans (by norm_num)
  | inr j =>
    simp [static,rowPrice,atomCost,w,target,degree,TwoFields.whereAt,outSite,inSite]

#print axioms static_low
#print axioms static_unit
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

