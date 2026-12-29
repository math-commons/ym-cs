import LoopMarkedInkReal
/-!
# A single signed account with all four matrix entries at every slot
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

open scoped Matrix.Norms.L2Operator
open Matrix
namespace Ink
variable {m n : ℕ}

open NormedSpace
variable (e : Fin m ≃ Fin n × Color × Color)
    (D : Fin n → Block) (F : Series (Fin m))

variable {N : Shape} {t b : ℝ} (C : Fin n → Chart N t b)
    {v : AngleSlot N → ℝ} (hb : b ≤ 1) (hv : ‖v‖ ≤ b)
    (T K : Series (Var N m))

variable {l : ℕ+} {σ ρ : ℝ} {hσ : 0 ≤ σ} {q : Fin m → Site N}
  {G G₁ : Field N → ℂ}

def tagsOf (C : Fin n → Chart N t b) (i : Fin m) := C (slot e i)

structure State (l : ℕ+) (hσ : 0 ≤ σ) (q : Fin m → Site N) (ρ : ℝ)
    (C : Fin n → Chart N t b) (G G₁ : Field N → ℂ) (T K : Series (Var N m)) : Prop where
  account : Account l hσ q ρ (tagsOf e C) (fun _ : Unit => left e) (fun _ => right e)
    G G₁ (fun _ => readout e 1) (fun _ => T) (fun _ => K)
  center : ev 0 K = 0

include hb in
theorem start {V : Contour N} (e : Fin m ≃ Fin V.word.length × Color × Color)
    (adm : Slice.Admitted G) (g : 0 ≤ ρ) :
    State e l hσ q ρ (ColourPath.cells t b V) G (ColourPath.mark V G) 0 0 := by
  refine ⟨⟨⟨adm,(ColourPath.starts (t:=t) V adm hb).2.1,?_⟩,fun _ => respects _ _,
    fun _ => ColourPath.cells_rotate _ _,?_,fun _ => cut_blank _⟩,?_⟩
  · intro u h
    change _ = G _ * ∑ _ : Unit, readout e 1 (seriesAt
      (bundle (ColourPath.cells t b V ∘ slot e) (left e) (right e) 0 0) (rc u))
    rw [Fintype.sum_unique,init e _ hb h,ColourPath.cells_loop]
    rfl
  · intro _
    refine ⟨⟨cut_blank _,cut_blank _⟩,fun j => ?_⟩
    rw [touch,cut_blank,sub_zero,zeroCost]
    exact g
  rw [ev_eq _ (by intro; simp),map_zero]

variable (state : State e l hσ q ρ C G G₁ T K)

include hb hv state in
theorem State.real :
    G₁ (expPoint t v) = G (expPoint t v) *
      readout e (observed C (expPoint t v)) (seriesAt (T+K) (rc v)) := by
  rw [state.account.input.2.2 v hv]
  unfold contractAt
  rw [Fintype.sum_unique,← convert e C hb hv T K]
  rfl

#print axioms State
#print axioms start
#print axioms State.real
end Ink
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot
