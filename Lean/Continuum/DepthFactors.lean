import DepthWhiten
import DepthPost
import MovingHaar
import OperatorPowers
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

open Smoothing.MatrixData RootGauge YMCS.SignedCover.TiltDisk
variable {H₀ : ℕ} {P : ℝ} {J J' : Laws M} {X X' : CoreRows M}
open YMCS.OutputRow
open TwoFields.Coarse (trimRows highPrice)
open Metric
variable {S S' : YMCS.AnalyticHistory.Map (fine l M) M}
    {g g' : Change l M} {x y : YMCS.AnalyticHistory.Family M}
    {a b₁ u₁ : YMCS.AnalyticHistory.Family (fine l M)} {m : ℕ}
    {R L ε δ η B₀ : ℝ}
variable {G : Shape}
open VacuumDensity VacuumDensity.Mixed VacuumDensity.Mixed.Susceptibility YMCS.Variation
open YMCS.Variation.Depth YMCS.Stationary YMCS.Stationary.Reduced
variable {t : ℝ}

variable {r s : ℕ → Transition l τ M} {c : ℝ}

variable {β : ℝ} {V₀ : Field (fine l M) → ℝ}
    {u v : ℕ → Sample p M p.T} {z : Sample p M p.T}
    {a₁ : ∀ i, Complete (u i)} {a₂ : ∀ i, Complete (v i)}

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {x₀ : E}

lemma product_reg [DecidableEq I] {s : Finset I} {f : I → E → ℂ}
    (h : ∀ i, ContDiffAt ℝ ω (f i) x₀) :
    ContDiffAt ℝ ω (fun x => ∏ i ∈ s, f i x) x₀ := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty]; exact contDiffAt_const
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i).mul ih

lemma determinant_reg [Fintype I] [DecidableEq I] {T : E → Matrix I I ℂ}
    (h : ∀ i j, ContDiffAt ℝ ω (fun x => T x i j) x₀) :
    ContDiffAt ℝ ω (fun x => (T x).det) x₀ := by
  simp only [Matrix.det_apply,Units.smul_def,zsmul_eq_mul]
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (product_reg fun i => h (σ i) i)

lemma det_field {U : E → Field M} (k : ℤ) (a : FieldAt U x₀) :
    ContDiffAt ℝ ω (fun x => determinant k (U x)) x₀ := by
  have e (i : Axis) (x y : Site M) (c d : Color) :
      ContDiffAt ℝ ω (fun w => Torus.shift (U w) i x y c d) x₀ := by
    unfold Torus.shift
    split
    · exact contDiffAt_const.mul (a _ _ _)
    exact contDiffAt_const
  have q : ContDiffAt ℝ ω (fun x => (Torus.dirac (U x)).det) x₀ := by
    apply determinant_reg
    intro i j
    simp only [Torus.dirac,Matrix.of_apply,Torus.hop]
    exact contDiffAt_const.sub (ContDiffAt.sum fun μ _ =>
      (contDiffAt_const.mul (e μ _ _ _ _)).add
        (contDiffAt_const.mul (Complex.conjCLE.contDiff.contDiffAt.comp x₀ (e μ _ _ _ _))))
  unfold determinant
  split
  · exact (Complex.conjCLE.contDiff.contDiffAt.comp x₀ q).pow _
  exact q.pow _

lemma det_nz (M : Shape) (k : ℤ) : determinant k (1 : Field M) ≠ 0 := by
  obtain ⟨_,_,_,_,w⟩ := WilsonFree.window_exists
  exact WilsonFree.physical_nz w (small_one w.pos) k

lemma haar_smooth (l : ℕ+) (M : Shape) :
    ContDiffAt ℝ ω (fun x : Space2 l M => (haarSin x:ℂ)) 0 := by
  apply Complex.ofRealCLM.contDiff.contDiffAt.comp (f := haarSin)
  exact real_product fun i => regular_sinc ((contDiffAt_piLp 2).mp contDiffAt_id i)

def hd (X : Space2 l M →L[ℝ] Space2 l M) := (mat X.toLinearMap).det

lemma hd_reg (x : Space2 l M →L[ℝ] Space2 l M) : ContDiffAt ℝ ω hd x := by
  apply determinant_reg (T := fun X : Space2 l M →L[ℝ] Space2 l M => mat X.toLinearMap)
  intro i j
  have w : ContDiffAt ℝ ω (fun X : Space2 l M →L[ℝ] Space2 l M => X (Slice.pulse j.1 j.2)) x :=
    contDiffAt_id.clm_apply contDiffAt_const
  exact Complex.ofRealCLM.contDiff.contDiffAt.comp x
    ((contDiffAt_piLp 2).mp ((contDiffAt_piLp 2).mp w i.1) i.2)

lemma hd_unit {X : Space2 l M →L[ℝ] Space2 l M} (a : YMCS.HighForm.Depth.Good X) : hd X ≠ 0 := by
  let Y := Ring.inverse X
  have q : (Y.toLinearMap.comp X.toLinearMap) = 1 := by
    exact congrArg ContinuousLinearMap.toLinearMap (Ring.inverse_mul_cancel _ (YMCS.HighForm.Depth.unit a))
  have e : hd Y * hd X = 1 := by
    rw [hd,hd,← Matrix.det_mul,← product,q,mat_one,Matrix.det_one]
  exact right_ne_zero_of_mul_eq_one e

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
