import LevelTailPower
/-!
# Degree three gains two local factors uniformly over every higher degree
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
variable {δ b t s J η : ℝ} {i : Axis} {o x : Site M} {e : Site M × Axis}
variable {T : OutputSeries M} {u v : Config M} {m : AngleSlot M →₀ ℕ}
variable {ι : Type} {f g : ι → ℂ}
namespace Higher
theorem difference2 (s : Finset ι) (h : 2 ≤ s.card)
    (hf : ∀ i, ‖f i‖ ≤ 1/2) (hg : ∀ i, ‖g i‖ ≤ 1/2)
    (pf : ∀ i, ‖f i‖ ≤ b) (pg : ∀ i, ‖g i‖ ≤ b)
    (he : 0 ≤ ε) (hd : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ 3*ε*b := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
  have y : 1 ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
  have z := product_half (s.erase i) he hf hg hd
  have w := product_one _ y hg pg
  rw [← mul_prod_erase s f hi,← mul_prod_erase s g hi]
  let u := ∏ j ∈ s.erase i, f j
  let v := ∏ j ∈ s.erase i, g j
  change ‖f i*u - g i*v‖ ≤ _
  rw [show f i*u-g i*v = f i*(u-v)+(f i-g i)*v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (pf i) z (norm_nonneg _) ((norm_nonneg _).trans (pf i)))
    (mul_le_mul (hd i) w (norm_nonneg _) he)).trans_eq (by ring)

theorem difference3 (s : Finset ι) (h : 3 ≤ s.card)
    (hf : ∀ i, ‖f i‖ ≤ 1/2) (hg : ∀ i, ‖g i‖ ≤ 1/2)
    (pf : ∀ i, ‖f i‖ ≤ b) (pg : ∀ i, ‖g i‖ ≤ b)
    (he : 0 ≤ ε) (hd : ∀ i, ‖f i - g i‖ ≤ ε) :
    ‖(∏ i ∈ s, f i) - ∏ i ∈ s, g i‖ ≤ 4*ε*b^2 := by
  obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < s.card)
  have y : 2 ≤ (s.erase i).card := by rw [card_erase_of_mem hi]; omega
  have z := difference2 _ y hf hg pf pg he hd
  have w := product_two _ y hg pg
  rw [← mul_prod_erase s f hi,← mul_prod_erase s g hi]
  let u := ∏ j ∈ s.erase i, f j
  let v := ∏ j ∈ s.erase i, g j
  change ‖f i*u - g i*v‖ ≤ _
  rw [show f i*u-g i*v = f i*(u-v)+(f i-g i)*v by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  exact (add_le_add (mul_le_mul (pf i) z (norm_nonneg _) ((norm_nonneg _).trans (pf i)))
    (mul_le_mul (hd i) w (norm_nonneg _) he)).trans_eq (by ring)

#print axioms difference2
#print axioms difference3

end Higher

end YMCS.Level.PureGuard
