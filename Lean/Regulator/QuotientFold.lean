import QuotientDisk
import ProjectSeries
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

variable {X : OutputSeries M} {Y : OutputSeries N} {i : LawIndex}


open YMCS.ProjectSeries YMCS.Occurrence

def slotsDown (s : Rect M N) (j : AngleSlot N) : AngleSlot M :=
  ((s.project j.1.1,j.1.2),j.2)

def compress (s : Rect M N) := fold (Finsupp.mapDomain.addMonoidHom (M := ℕ) (slotsDown s))

lemma fold_paid (s : Rect M N) (Y : OutputSeries N) : ‖compress s Y‖ ≤ ‖Y‖ := by
  have d := (reconstruct Y).map (compress s) (continuous_fold _)
  rw [← d.tsum_eq]
  apply (tsum_of_norm_bounded (absolute Y).1.hasSum _).trans (absolute Y).2
  intro m
  simp [compress,basis_fold,norm_atom]

lemma as_test (X : OutputSeries M) (z : AngleSlot M → ℂ) (h : ∀ i, ‖z i‖ ≤ 1) :
    YMCS.Evaluation.test (character _ h) X = complexValue X z := by
  change (∑' m, YMCS.Occurrence.power z m * entry m X) = _
  unfold complexValue
  apply tsum_congr
  intro m
  simp [YMCS.Occurrence.power,slots,prod_sigma,Finsupp.prod,mul_comm]

lemma fold_test (s : Rect M N) (Y : OutputSeries N) (z : AngleSlot M → ℂ)
    (h : ∀ i, ‖z i‖ ≤ 1) :
    YMCS.Evaluation.test (character _ h) (compress s Y) = complexValue Y (upValue s z) := by
  have e : ∀ j, ‖upValue s z j‖ ≤ 1 := fun j => h _
  rw [← as_test _ _ e]
  apply YMCS.ProjectSeries.repeated
  intro m
  change YMCS.Occurrence.power (upValue s z) m = YMCS.Occurrence.power z (Finsupp.mapDomain (slotsDown s) m)
  unfold YMCS.Occurrence.power
  rw [Finsupp.prod_mapDomain_index (by simp) (fun _ => pow_add _)]
  rfl

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
