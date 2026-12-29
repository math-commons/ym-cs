import LoopMarkedCoverDualInside
/-!
# Constructing a block-diagonal choice of claimed intervals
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

variable {o : ℕ} (D : Panel.Family N o) {μ κ α : ℝ}
    (w : ∀ j k : Fin n, Choice C.rule j k)
    (z : ∀ j k : Fin o, Choice D.rule j k)
    (sp : Reach C w σ μ κ) (sq : Reach D z σ μ κ)
    (cw : ∀ j k, (w j k).claimed) (cz : ∀ j k, (z j k).claimed)
    (bound : μ ≤ σ) (ok : 0 ≤ κ)

def Across (l : ℕ+) (i : ℕ) (σ α : ℝ) := 0 < α ∧
  ∀ j k, α ≤ σ*gap (C.origin j) (D.origin k) / (l.val:ℝ)^i

def sameHalf (n : ℕ) {k : ℕ} (i j : Fin k) := i.val < n ↔ j.val < n

def localCase (σ μ κ : ℝ) (j k : Fin n) (q : Prop) :=
  ∃ y : Choice C.rule j k, (y.claimed ↔ q) ∧ ∀ x ∈ y.hull,
    μ*gap (C.origin x) (C.origin j) ≤ κ + σ*gap (C.origin j) (C.origin k)

lemma Interior.member {j k : Fin n} {q : Prop}
    (a : Interior C σ μ κ j k) (b : q) : localCase C σ μ κ j k q := by
  obtain ⟨_,w,h⟩ := a
  exact ⟨_,iff_of_true w b,h⟩

include hσ bound ok in
lemma exterior (j k : Fin n) {q : Prop} (a : ¬ q) : localCase C σ μ κ j k q := by
  refine ⟨residual _ _ _,iff_of_false id a,?_⟩
  intro x h
  have u : 0 ≤ gap (C.origin j) (C.origin k) := dist_nonneg
  rcases mem_insert.mp h with rfl|y
  · simp only [gap,dist_self,mul_zero]
    exact add_nonneg ok (mul_nonneg hσ u)
  obtain rfl := mem_singleton.mp y
  rw [gap,gap,dist_comm]
  exact (mul_le_mul_of_nonneg_right bound u).trans (le_add_of_nonneg_left ok)

#print axioms Across
#print axioms Interior.member
#print axioms exterior
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

