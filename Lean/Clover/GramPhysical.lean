import GramTrim
/-!
# Uniform local real correction and signed phase for the first physical output
-/
set_option autoImplicit false
noncomputable section
open Finset Filter Real MeasureTheory
open scoped Classical Topology Matrix.Norms.L2Operator
namespace YMCS.Level.PureGuard
open YMCS.Torus YMCS.Torus.Vacuum Comparison Cells Forest Slice Prediction
open Slice.Continuation ScoreRows ScoreRows.Propagation Assembly
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.Level.Noise
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
open Schur.Window Schur.Window.Density
open ScoreRows.Propagation.VacuumDensity.Mixed
variable {l : ℕ+} {M : Shape} {r K ε β y h a : ℝ}
open ScoreRows.Propagation.VacuumDensity
open Slice.Continuation.Combined.Axial Smoothing.MatrixData

namespace FirstChart
variable {q δ t J ρ : ℝ} {k : ℕ}

def CompleteRows (l : ℕ+) (q cap B₀ : ℝ) (out : Continuation.Ledger) :=
  ∀ k : ℕ, 1 ≤ k → ∃ ε₀ : ℝ, 0 < ε₀ ∧
  ∀ {δ t J ρ h : ℝ} (ht : 0 < t), t ≤ out.r → 0 < ρ → ρ ≤ out.ρ →
    h ≤ ρ → max out.K B₀ ≤ J → δ ≤ cap →
  ∀ {M : Shape} {β : ℝ} (b : 0 < β/l.val),
    (√(β/l.val))⁻¹ ≤ ε₀ → (√(β/l.val))⁻¹ ≤ δ →
    ∀ {B E : Branch l M β 1 (fun V => β * Torus.energy V)}
      {Q : Field M → ℝ} {m H z D : ℝ} {W : Comparison.Window l M},
      AtCore B (fun V => β * Torus.energy V) Q E q m H z D →
      Physical E W (q/2) (√(β/l.val))⁻¹ δ →
      let X := (Laws.start _ β k).out (trimTube W h).cut b.le
      Tent.LocalCorrection ht J ρ h (β/l.val) k X Q ∧ SignedInput.Rows X ht J ρ h k

theorem first_complete (hl : 2 ≤ l.val) (hq : 0 < q) :
    ∃ out : Continuation.Ledger, ∃ cap B₀ : ℝ, 0 < cap ∧ 0 ≤ B₀ ∧ CompleteRows l q cap B₀ out := by
  obtain ⟨out,cap,B₀,hcap,hB,f⟩ := joint_push hl hq
  refine ⟨out,cap,B₀,hcap,hB,fun k hk => ?_⟩
  obtain ⟨ε₀,p,earn⟩ := f k hk
  refine ⟨ε₀,p,?_⟩
  intro δ t J ρ h ht rate hy rad sub cost top N β b low clip B E Q m H z D W core phys
  have hb := (div_pos_iff_of_pos_right (by positivity : 0 < (l.val:ℝ))).mp b
  obtain ⟨step,heat₀⟩ := units b
  have hs : 0 ≤ heat 1 (√(β/l.val))⁻¹ := heat₀.symm ▸ b.le
  have g := earn hb (inv_pos.mpr (sqrt_pos.mpr b)) low clip top step core phys hs
  simp only [heat₀] at g
  exact joint_rows g b hy sub rate rad (max_le_iff.mp cost).1 (max_le_iff.mp cost).2
    (fun _ hu => trim_eq (Laws.start _ β k) W b.le hu)

#print axioms first_complete
end FirstChart

end YMCS.Level.PureGuard
