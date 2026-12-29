import LevelMomentSpin
/-!
# Cancel every linear product before taking absolute values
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
open YMCS.Marked.FiniteLevel.FiveBox.LocalDet
open scoped ComplexConjugate
variable {U V W : Field M} {g : Frames M} {A : Field M → ℝ} {C : Schur.Cov M}
  {G : Dens M} {I : Laws M} {P : Plan l 1} {n k : ℕ} {J t ρ : ℝ}

theorem centered_product {X : Type} (s : Finset X) {z : Fin 4 → X → ℂ}
    (hε : 0 ≤ ε) (small : ε ≤ 1) (hz : ∀ p i, ‖z p i‖ ≤ ε)
    (e : ∀ i, ∑ p, z p i = 0) :
    ‖∑ p, ((∏ i ∈ s, z p i) - ∏ _i ∈ s, (0:ℂ))‖ ≤ 4 * ε^2 := by
  by_cases empty : s = ∅
  · simp [empty]; positivity
  have hn : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr empty
  have eq : (∏ _i ∈ s, (0:ℂ)) = 0 := prod_eq_zero (s:=s) hn.choose_spec rfl
  simp only [eq,sub_zero]
  by_cases unit : s.card = 1
  · obtain ⟨i,rfl⟩ := Finset.card_eq_one.mp unit
    simp only [prod_singleton,e,norm_zero]
    positivity
  have large : 2 ≤ s.card := by have := Finset.card_pos.mpr hn; omega
  refine (norm_sum_le _ _).trans ?_
  have v (p : Fin 4) : ‖∏ i ∈ s, z p i‖ ≤ ε^2 := by
    rw [norm_prod]
    calc
      _ ≤ ∏ _i ∈ s, ε := prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hz p i
      _ ≤ ε^2 := by rw [prod_const]; exact pow_le_pow_of_le_one hε small large
  exact (sum_le_sum (s:=univ) (fun p _ => v p)).trans_eq (by simp)

theorem centered_mon {X : Type} (m : X →₀ ℕ) (T : Series X)
    {z : Fin 4 → X → ℂ} (hε : 0 ≤ ε) (small : ε ≤ 1) (hz : ∀ p i, ‖z p i‖ ≤ ε)
    (e : ∀ i, ∑ p, z p i = 0) :
    ‖∑ p, (Hol.mon T m (z p) - Hol.mon T m 0)‖ ≤ (4 * ε^2) * ‖entry m T‖ := by
  simp only [Hol.mon,Pi.zero_apply,← mul_sub,← mul_sum,norm_mul]
  rw [mul_comm (4 * ε^2)]
  exact mul_le_mul_of_nonneg_left (centered_product (slots m) (z:=fun p i => z p i.1)
    hε small (fun p i => hz p i.1) (fun i => e i.1)) (norm_nonneg _)

#print axioms centered_product
#print axioms centered_mon

end YMCS.Level.PureGuard
