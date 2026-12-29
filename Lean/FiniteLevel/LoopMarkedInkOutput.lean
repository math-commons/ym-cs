import LoopMarkedInkTotal
/-!
# The retained Wilson ratio with one matrix contraction and global error bounds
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
    (C : Contour N)
    (π₁ : Plan s₀ s R K t b τ δ ξ Z μ₁ H₁ hσ N β₀ k i M β J U)

namespace Ink
variable {r : ℕ} (e : Fin r ≃ Fin C.word.length × Color × Color)

open NormedSpace
variable {V : Boxes C M t b} {T K₁ : Series (Var M r)}
    {X : Fin r → Series (Fin r)}
    (w₁ : ℝ)

def Formula (V : Boxes C M t b) (T : Series (Var M r))
    (X : Fin r → Series (Fin r)) (R : Series (Fin r)) : Prop :=
  ‖R‖ ≤ r * totalBill s δ β₀ w₁ β ∧
  ‖T‖ ≤ r * fixed s δ β₀ w₁ ∧
  ∀ v : AngleSlot M → ℝ, ‖v‖ ≤ b →
    J (expPoint t v) ≠ 0 ∧
    U (ColourPath.mark C (Laws.start N β₀ k).a) (expPoint t v) / J (expPoint t v) =
      readout e (observed V (expPoint t v))
        (exp (assemble X) * exp R * exp (frozen (rc v) T))

def Output : Prop :=
  ∃ (V : Boxes C M t b) (T K₁ : Series (Var M r)) (X : Fin r → Series (Fin r)),
    Tracks C π₁ e w₁ V T K₁ X ∧
    Formula (s:=s) (δ:=δ) (β₀:=β₀) (β:=β) (k:=k) (J:=J) (U:=U)
      C e w₁ V T X (frozen 0 K₁ - assemble X)

lemma Tracks.formula (h : Tracks C π₁ e w₁ V T K₁ X) (a : 0 < i) (b₀ : b ≤ 1) :
    Formula (s:=s) (δ:=δ) (β₀:=β₀) (β:=β) (k:=k) (J:=J) (U:=U)
      C e w₁ V T X (frozen 0 K₁ - assemble X) := by
  obtain ⟨_,_,state,y,nz⟩ := h
  have bare : Bare K₁ := state.account.credits ()
  refine ⟨total_error _ _ (by intro; simp) state.center bare y,all_mixed T
      (state.account.mixed ()),?_⟩
  intro v g
  refine ⟨nz a v g,(div_eq_iff (nz a v g)).mpr ?_⟩
  rw [mul_comm,State.real e V b₀ g T K₁ state,seriesAt,freeze_plus _ _
    (rc_unit (unit_box (g.trans b₀))),still K₁ (rc_unit (unit_box (g.trans b₀))) bare,
    ← NormedSpace.exp_add,← NormedSpace.exp_add]
  congr 3
  abel

#print axioms Formula
#print axioms Output
#print axioms Tracks.formula
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
