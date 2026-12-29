import QuotientRows
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
noncomputable section
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)
open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
open Forest (Tall count)
namespace Combined.Axial
open Real
variable {l : ℕ+} {τ F D V a : ℝ} {k : ℤ} {M : Shape} {n : ℕ} {p : Setup l τ k}

open Forest.Repeated
namespace RegularCover

variable {N : Shape} {γ K μ σ T T₀ T₁ T₂ x y z : ℝ}
  {Q : ℕ → (ℕ → Level) → Prop}

variable {G H : Shape} {m : ℕ+} {B : ℝ} {j : ℕ}
variable {A C E b d ρ : ℝ} {u : Comparison.Budget}

variable {D' C' : ℝ} {m₀ : ℕ}

open YMCS.SignedCover.TiltDisk
variable {J : Laws M} {J' : Laws N} {s : Rect M N}


variable {P : AngleBox M p.c → ℂ} {U : Field M}

variable {X : OutputSeries M}

def complexValue (X : OutputSeries M) (z : AngleSlot M → ℂ) :=
  ∑' m, entry m X * ∏ i ∈ slots m, z i.1

lemma complex_value_bound (m : AngleSlot M →₀ ℕ) {z : AngleSlot M → ℂ}
    (h : ∀ i, ‖z i‖ ≤ 1) :
    ‖entry m X * ∏ i ∈ slots m, z i.1‖ ≤ ‖entry m X‖ := by
  rw [norm_mul,norm_prod]
  exact mul_le_of_le_one_right (norm_nonneg _) (prod_le_one (fun _ _ => norm_nonneg _)
    (fun i _ => h i.1))

lemma complex_bounded (X : OutputSeries M) {z : AngleSlot M → ℂ}
    (h : ∀ i, ‖z i‖ ≤ 1) :
    ‖complexValue X z‖ ≤ ‖X‖ :=
by
  have b := fun m => complex_value_bound (X := X) m h
  have c := (absolute X).1.of_norm_bounded b
  exact (norm_tsum_le_tsum_norm c.norm).trans
    ((c.norm.tsum_le_tsum b (absolute X).1).trans (absolute X).2)

lemma cube_series (p : Setup l τ k) (X : OutputSeries M) :
    Continuous (fun u : AngleBox M p.c => Scalar.value X u.val) := by
  refine continuous_tsum (fun m => ?_) (absolute X).1 (fun m u => ?_)
  · refine continuous_const.mul (continuous_finsetProd _ (fun j _ => ?_))
    exact Complex.continuous_ofReal.comp ((continuous_apply j.1).comp continuous_subtype_val)
  exact complex_value_bound (z := fun i => (u.val i:ℂ)) m fun i => by
    rw [Complex.norm_real,Real.norm_eq_abs]
    exact (norm_le_pi_norm u.val i).trans (u.property.trans (smaller p).le)

lemma complex_on {U : Set ℂ} (X : OutputSeries M)
    (z : ℂ → AngleSlot M → ℂ) (i : IsOpen U)
    (h : ∀ j, DifferentiableOn ℂ (fun w => z w j) U)
    (v : ∀ w ∈ U, ∀ j, ‖z w j‖ ≤ 1) :
    DifferentiableOn ℂ (fun w => complexValue X (z w)) U := by
  apply Complex.differentiableOn_tsum_of_summable_norm (absolute X).1
    (F := fun m w => entry m X * ∏ i ∈ slots m, z w i.1)
    _ i
  · exact fun m w e => complex_value_bound m (v w e)
  intro m
  exact DifferentiableOn.const_mul (DifferentiableOn.fun_finsetProd
    (u := slots m) (f := fun j w => z w j.1) (fun j _ => h j.1)) _

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
