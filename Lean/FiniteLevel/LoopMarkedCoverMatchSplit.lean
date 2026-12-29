import LoopMarkedCoverMatchBlock
/-!
# The clearing rate splits into two solo rates without a comparison error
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

variable {o : ℕ} (D : Panel.Family N o)
    {P : Fin i → MatrixAt n} {Q : Fin i → MatrixAt o} {R : Fin i → MatrixAt (n+o)}

variable (a : Realized C π₁ P) (f : Realized D π₁ Q) (h : Realized (C.combine D) π₁ R)
    (d₀ : 0 < δ) (w : ∀ j k, Choice (C.combine D).rule j k)
    (wt : Within (n:=n) (o:=o) w)

include a f h d₀ wt in
lemma two_totals (x : Fin i) :
    total (C.combine D).rule w (R x) = (∑ j, ∑ k, P x j k) + ∑ j, ∑ k, Q x j k := by
  have z (j k : Fin (n+o)) :
      (j = k ∨ (w j k).claimed) ↔ sameHalf n j k := by
    rw [wt j k]
    exact ⟨Or.rec (fun h => by rw [h];rfl) id,Or.inr⟩
  rw [by_rows (C.combine D) w]
  simp only [z,Fin.sum_univ_add]
  simp [sameHalf,low_block C π₁ D a h d₀,high_block C π₁ D f h d₀]

include a f h d₀ wt in
theorem split_rate :
    PairSum.rate (C.combine D).rule R w = selfRate C π₁ + selfRate D π₁ := by
  rw [PairSum.rate,self_eq _ π₁ a d₀,self_eq _ π₁ f d₀,fullRate,fullRate,← mul_add,
    ← sum_add_distrib]
  exact congrArg ((3/2:ℝ)*·) (sum_congr rfl (fun x _ => two_totals C π₁ D a f h d₀ w wt x))

#print axioms two_totals
#print axioms split_rate
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

