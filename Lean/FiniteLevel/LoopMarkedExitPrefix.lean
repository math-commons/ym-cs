import LoopMarkedExitTest
/-!
# Bounds on clipped densities record one exact prefix ratio each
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

def inserted (Y : Field M) :=
  let _plan := π₁
  U (C.mark (Laws.start N β₀ k).a) Y

def CoversRatio (f : ℝ) :=
  ∀ V, ‖clip t b i (inserted C π₁) V‖ ≤ f * ‖clip t b i J V‖

lemma covers_from_ratio {f : ℝ} (ok : C.valid) (live : 0 < i)
    (h : ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
      J (expPoint t v) ≠ 0 ∧ ‖rawRatio C π₁ v‖ ≤ f) : CoversRatio C π₁ f := by
  intro V
  by_cases y : Reenters t b V
  · rw [clip_inside y,clip_inside y]
    have a := on_orbit C π₁ 1 ok (c₀:=f) y
      (fun v d => ⟨(h v d).1,by rw [one_mul]; exact (h v d).2⟩)
    simpa only [readout,one_mul,inserted] using a
  simp [clip,live.ne',show V ∉ tube M t b from y]

lemma covers_bare (adm : Slice.Admitted (Laws.start N β₀ k).a)
    {f : ℝ} (z : 1 ≤ f) :
    CoversRatio C
      (Plan.start (s₀:=s₀) (s:=s) (R:=R) (K:=K) (t:=t) (c:=b) (τ:=τ)
        (δ:=δ) (ξ:=ξ) (Z:=Z) (μ₁:=μ₁) (H₁:=H₁) (hσ:=hσ) adm) f := by
  intro V
  simp only [clip,if_true,inserted,id_eq,Family.mark,norm_mul]
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((C.bound _).trans z) (norm_nonneg _)

#print axioms covers_from_ratio
#print axioms covers_bare
end PairSum
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

