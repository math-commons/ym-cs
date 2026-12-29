import LoopMarkedExitOne
/-!
# Uniform deterministic forward acceptance after the extra output restriction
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

open Combined.Axial Forest

def Tunnel (l : ℕ+) (t b r₀ r₁ : ℝ) (m₀ : ℕ) :=
  ∀ M : Shape, Tall m₀ M → ∀ W : Comparison.Window l M,
    Forward W.cut r₀ r₀ → Forward (restrictTo W t b).cut r₁ r₁

theorem tunnel (l : ℕ+) (ht : 0 < t) (hb : 0 < b) {r₀ : ℝ} (hr : 0 < r₀) :
    ∃ (m₀ : ℕ) (r₁ : ℝ), 0 < r₁ ∧ r₁ ≤ r₀ ∧ Tunnel l t b r₀ r₁ m₀ := by
  obtain ⟨p,hp,inside⟩ := inscribe ht hb
  obtain ⟨m₀,e,h,frame⟩ := YMCS.Torus.GaugeCover.input p hp
  obtain ⟨r,y,_,z⟩ := lower_faces l zero_lt_one h
  refine ⟨m₀,min r₀ r,lt_min hr y,min_le_left _ _,?_⟩
  intro M tall W pass U V f n
  have a := pass U V (fun x i j => (f x i j).trans (min_le_left _ _))
    (fun x => (n x).trans (min_le_left _ _))
  have g : LowNoise U V r := fun x => (n x).trans (min_le_right _ _)
  have c := g.coarse (fun x i j => (f x i j).trans (min_le_right _ _))
  obtain ⟨u,k⟩ := frame M tall V (fun x i j => (c x i j).trans z.le)
  obtain ⟨v,w,d⟩ := inside k
  have q : Reenters t b V := enter_iff.mpr ⟨u,v,by simpa using w,d.symm⟩
  simpa [Comparison.Window.cut,restrictTo,Set.indicator,q] using a

#print axioms Tunnel
#print axioms tunnel
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

