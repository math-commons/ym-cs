import LoopMarkedColdDecay
/-!
# Measurable gauge-covariant chart restriction of a marked or unmarked prefix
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

def clip (t b : ℝ) (i : ℕ) (F : Field M → ℂ) : Field M → ℂ :=
  if i = 0 then F else (tube M t b).indicator F

lemma clip_admitted {F : Field M → ℂ} (a : Slice.Admitted F) (t b : ℝ) (i : ℕ) :
    Slice.Admitted (clip t b i F) := by
  rw [clip]
  split
  · exact a
  refine ⟨a.meas.indicator (tube_visible _ _ _),a.int.indicator (tube_visible _ _ _),?_⟩
  intro g V
  by_cases x : Reenters t b V
  · simp [tube,Set.indicator,a.inv,x,(enter_rot g V).mpr x]
  simp [tube,Set.indicator,x,mt (enter_rot g V).mp x]

lemma clip_inside {V : Field M} (h : Reenters t b V) (F : Field M → ℂ) (i : ℕ) :
    clip t b i F V = F V := by
  unfold clip
  split
  · rfl
  exact Set.indicator_of_mem (show V ∈ tube M t b from h) _

lemma clip_outside {V : Field M} (h : ¬ Reenters t b V) (F : Field M → ℂ) (i : ℕ) :
    clip t b (i+1) F V = 0 := by
  rw [clip,if_neg (Nat.succ_ne_zero i)]
  exact Set.indicator_of_notMem (show V ∉ tube M t b from h) _

lemma clip_bound (F : Field M → ℂ) (i : ℕ) (t b : ℝ) (V : Field M) :
    ‖clip t b i F V‖ ≤ ‖F V‖ := by
  rw [clip]
  split
  · exact le_rfl
  by_cases h : V ∈ tube M t b <;> simp [h]

#print axioms clip_admitted
#print axioms clip_inside
#print axioms clip_outside
#print axioms clip_bound
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

