import LoopMarkedCoverMatchAlign
/-!
# Extracted rows are independent of prices, colors and spectators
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

def Realized (P : Fin i → MatrixAt n) := ∃ w : ℝ, Chain C w π₁ (List.ofFn P)

variable (a : Realized C π₁ P) (f : Realized D π₁ Q) (d₀ : 0 < δ)
    (j k : Fin n) (u v : Fin o)
    (same : (C.linear t b j).value = (D.linear t b u).value)
    (comp : (C.linear t b k).value = (D.linear t b v).value)

include a f d₀ same comp in
theorem common (x : Fin i) : P x j k = Q x u v := by
  obtain ⟨_,y⟩ := a
  obtain ⟨_,z⟩ := f
  have h := align C π₁ D y z d₀ j k u v same comp
  rw [List.map_ofFn,List.map_ofFn,List.ofFn_inj] at h
  exact congrFun h x

include a d₀ in
theorem unique {S : Fin i → MatrixAt n} (u : Realized C π₁ S) : P = S := by
  funext x j k
  exact common C π₁ C a u d₀ j k j k rfl rfl x

#print axioms common
#print axioms unique
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

