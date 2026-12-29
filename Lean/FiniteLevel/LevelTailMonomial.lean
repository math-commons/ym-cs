import LevelTailFilter
/-!
# A uniform remainder estimate on the occupied slots of one monomial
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
def piece (T : OutputSeries M) (m : AngleSlot M →₀ ℕ) (u v : Config M) (s : ℝ) :=
  Hol.mon T m (stretch u s) - Hol.mon T m (stretch v s)

lemma piece_eq (T : OutputSeries M) (m : AngleSlot M →₀ ℕ) (u v : Config M) (t : ℝ) :
    comb t (piece T m u v) = factor t (slots m).card • (Hol.mon T m u - Hol.mon T m v) := by
  simp only [comb,piece,mono_scale,one_pow,one_smul,← smul_sub,smul_smul,← sub_smul,← add_smul]
  rfl

lemma piece_small (h : (slots m).card < 3) :
    comb t (piece T m u v) = 0 := by
  rw [piece_eq]
  interval_cases a : (slots m).card
  · simp [Hol.mon,card_eq_zero.mp a]
  · rw [first_zero,zero_smul]
  rw [second_zero,zero_smul]

theorem piece_bound (h : 0 < t) (sm : t ≤ 1) (he : 0 ≤ ε)
    (hu : ∀ i, ‖u i‖ ≤ 1/2) (hv : ∀ i, ‖v i‖ ≤ 1/2)
    (hd : ∀ i, ‖u i - v i‖ ≤ ε)
    (pu : ∀ i ∈ m.support, ‖u i‖ ≤ b) (pv : ∀ i ∈ m.support, ‖v i‖ ≤ b) :
    ‖comb t (piece T m u v)‖ ≤ 28*t^2*ε*b^2*‖entry m T‖ := by
  by_cases z : (slots m).card < 3
  · rw [piece_small z,norm_zero]
    positivity
  have hb : 0 ≤ b := by
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < (slots m).card by omega)
    exact (norm_nonneg _).trans (pu i.1 (mem_sigma.mp (show i ∈ m.support.sigma _ from hi)).1)
  let cut (w : Config M) (i : Σ _ : AngleSlot M, ℕ) := if i.1 ∈ m.support then w i.1 else 0
  have prod (w : Config M) : (∏ i ∈ slots m, cut w i) = ∏ i ∈ slots m, w i.1 :=
    prod_congr rfl fun i hi => if_pos (mem_sigma.mp (show i ∈ m.support.sigma _ from hi)).1
  have y := difference3 (slots m) (le_of_not_gt z) (f:=cut u) (g:=cut v)
    (fun i => by unfold cut; split; exact hu _; norm_num)
    (fun i => by unfold cut; split; exact hv _; norm_num)
    (fun i => by unfold cut; split; exact pu _ ‹_›; simpa)
    (fun i => by unfold cut; split; exact pv _ ‹_›; simpa)
    he (fun i => by unfold cut; split; exact hd _; simpa)
  rw [prod,prod] at y
  rw [piece_eq,norm_smul,Real.norm_eq_abs,Hol.mon,Hol.mon,← mul_sub,norm_mul]
  exact (mul_le_mul (factor_bound h sm _ (le_of_not_gt z))
    (mul_le_mul_of_nonneg_left y (norm_nonneg _)) (by positivity) (by positivity)).trans_eq (by ring)

#print axioms piece_eq
#print axioms piece_bound

end Higher

end YMCS.Level.PureGuard
