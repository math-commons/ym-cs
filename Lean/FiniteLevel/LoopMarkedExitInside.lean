import LoopMarkedExitClip
/-!
# The marked numerator depends only on entering fine fields at each accepted step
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
variable {ε : ℝ} {W : Comparison.Window l M} {F : Field (fine l M) → ℂ}
    (adm : Slice.Admitted F) (ret : Continuation.Returns E W t b ε δ) {u : ℝ} (hu : 0 ≤ u)

include adm ret in
theorem kept_inside (i : ℕ) (u : ℝ) {V : Field M} (v : V ∈ Continuation.patch M t b) :
    (restrictTo W t b).cut.applyK u (clip t b i F) V =
      W.cut.applyK u F V := by
  rw [Comparison.Window.section_eq _ (clip_admitted adm t b i),
    Comparison.Window.section_eq _ adm,same_fiber v]
  apply setIntegral_congr_fun (W.measurable_fiber _)
  intro X h
  obtain ⟨x,c,rfl⟩ := v
  have m : ‖x‖ ≤ b := by simpa using c
  obtain ⟨d⟩ := ret.forms x m
  have a := ret.cut x m d
  rw [a.1.same] at h
  obtain ⟨_,⟨Y,v₀,rfl⟩,rfl⟩ := h
  dsimp only
  rw [a.1.restore_eq,clip_inside (a.2 Y v₀)]

include adm ret hu in
theorem kept_orbit (i : ℕ) {V : Field M} (v : Reenters t b V) :
    (restrictTo W t b).cut.applyK u (clip t b i F) V =
      W.cut.applyK u F V := by
  obtain ⟨g,h⟩ := enter_iff.mp v
  rw [← ((restrictTo W t b).closed (clip_admitted adm t b i) hu).inv g V,
    ← (W.closed adm hu).inv g V]
  exact kept_inside adm ret i u h

#print axioms kept_inside
#print axioms kept_orbit
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

