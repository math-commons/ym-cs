import LoopMarkedPanelConvert
/-!
# The zero-log starting account for multiple physical contours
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
namespace Panel
open Ink
variable {m n : ℕ}
variable {r : ℕ} {N M : Shape}


variable {d : ℕ+} (g : Fin m ≃ Fin (4*n) × Fin d.val) (p : Rule n)
    (D : Fin n → Block) (F : Series (Fin m))
open NormedSpace
variable {t b : ℝ} (C : Fin n → Chart N t b) {v : AngleSlot N → ℝ}
    (hb : b ≤ 1) (hv : ‖v‖ ≤ b) (T K : Series (Var N m))
variable {l : ℕ+} {σ ρ : ℝ} {hσ : 0 ≤ σ} {q : Fin m → Site N}
    {G G₁ : Field N → ℂ}

structure Ledger (l : ℕ+) (hσ : 0 ≤ σ) (q : Fin m → Site N) (ρ : ℝ)
    (C : Fin n → Chart N t b) (G G₁ : Field N → ℂ) (T K : Series (Var N m)) : Prop where
  account : Account l hσ q ρ (sheets g C)
    (fun _ : Unit => Ink.left (labels g)) (fun _ => Ink.right (labels g))
    G G₁ (fun _ => ruleAt g p 1) (fun _ => T) (fun _ => K)
  center : ev 0 K = 0

include hb in
theorem first (V : Family N n) (ok : V.valid) (adm : Slice.Admitted G) (y : 0 ≤ ρ) :
    Ledger g V.rule l hσ q ρ (V.linear t b) G (V.mark G) 0 0 := by
  refine ⟨⟨⟨adm,ok G adm,?_⟩,fun _ => decodes _ _ _ _,
    fun _ => V.rotates _ _ _,?_,fun _ => cut_blank _⟩,?_⟩
  · intro u h
    change _ = G _ * ∑ _ : Unit, ruleAt g V.rule 1 (seriesAt
      (bundle (sheets g (V.linear t b)) (Ink.left (labels g)) (Ink.right (labels g)) 0 0) (rc u))
    rw [Fintype.sum_unique,init_all g _ _ hb h]
    rfl
  · intro _
    refine ⟨⟨cut_blank _,cut_blank _⟩,fun j => ?_⟩
    rw [touch,cut_blank,sub_zero,zeroCost]
    exact y
  rw [ev_eq _ (by intro; simp),map_zero]

include hb hv in
theorem Ledger.real (state : Ledger g p l hσ q ρ C G G₁ T K) :
    G₁ (expPoint t v) = G (expPoint t v) *
      ruleAt g p (Ink.observed C (expPoint t v)) (seriesAt (T+K) (rc v)) := by
  rw [state.account.input.2.2 v hv]
  unfold contractAt
  rw [Fintype.sum_unique,← convert_all g p C hb hv T K]
  rfl

#print axioms Ledger
#print axioms first
#print axioms Ledger.real
end Panel
end YMCS.Torus.WilsonLoop.Marked.Ball.Slot

