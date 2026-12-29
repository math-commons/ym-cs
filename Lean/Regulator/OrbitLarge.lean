import MassSecant
import LiftLimit
import TwinScale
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

lemma expand_units (M : Shape) (j : ℕ) :
    Forest.count (expand M j) = Forest.count M*((j:ℝ)+1)^3 := by
  rw [Bridge.Chart.count_three,Bridge.Chart.count_three]
  simp [expand]
  ring

lemma side_n (M : Shape) (j : ℕ) : SideFloor 1 ((j:ℝ)+1) (expand M j) := by
  intro i
  rw [one_mul]
  change (j:ℝ)+1 ≤ (((M i).val * (j+1):ℕ):ℝ)
  simpa only [Nat.cast_add,Nat.cast_one] using
    (show (((j+1:ℕ):ℝ)) ≤ (((M i).val * (j+1):ℕ):ℝ) by
      exact_mod_cast Nat.le_mul_of_pos_left (j+1) (M i).pos)

lemma next_height : Tendsto (fun j : ℕ => (j:ℝ)+1) atTop atTop :=
  tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop

lemma eventually_height (q : 0 < σ) (T₀ F : ℝ) :
    ∀ᶠ j : ℕ in atTop, T₀ ≤ (j:ℝ)+1 ∧ F ≤ exp (σ*((j:ℝ)+1)/2) := by
  have b : Tendsto (fun T : ℝ => exp (σ*T/2)) atTop atTop :=
    Real.tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop q).atTop_div_const (by norm_num))
  exact next_height.eventually ((eventually_ge_atTop T₀).and (b.eventually (eventually_ge_atTop F)))

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
