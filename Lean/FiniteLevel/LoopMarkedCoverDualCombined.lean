import LoopMarkedCoverDualCases
/-!
# Uniform paired reach and exact identification of the unclaimed pairs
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

def Within {n o : ℕ} {P : Panel.Rule (n+o)}
    (u : ∀ j k, Choice P j k) := ∀ j k, (u j k).claimed ↔ sameHalf n j k

include sp sq cw cz bound hσ in
theorem unite (g : Across C D l i σ α) :
    ∃ u : ∀ j k, Choice (C.combine D).rule j k, Within (n:=n) (o:=o) u ∧
      Reach (C.combine D) u σ μ κ ∧ Distant (C.combine D) u l i σ α := by
  have y := both (hσ:=hσ) C D w z sp sq cw cz bound
  unfold localCase at y
  choose u hu g₀ using y
  refine ⟨u,hu,⟨sp.1,g₀⟩,g.1,?_⟩
  exact fun j k t => g.separates C D j k (mt (hu j k).2 t)

lemma identity_single (C : Contour N) :
    (Panel.single C).rule.fn 1 = 1 := by
  change Matrix.trace (word (1 : Fin C.word.length → Block)) / 2 = 1
  rw [word_one]
  norm_num [Matrix.trace,Color,Fin.sum_univ_two]

lemma identity_dual (C D : Contour N) :
    ((Panel.single C).combine (Panel.single D)).rule.fn 1 = 1 := by
  change (Panel.single C).rule.fn 1 * (Panel.single D).rule.fn 1 = 1
  rw [identity_single,identity_single,mul_one]

#print axioms unite
#print axioms identity_single
#print axioms identity_dual
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

