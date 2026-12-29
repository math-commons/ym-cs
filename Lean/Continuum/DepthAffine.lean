import DepthQualitative
import MarkedIntegral

/-! Affine dependence at the level of the complete source series. -/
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
open YMCS.Vertices
open YMCS.MarkedIntegral (Bounded)
open TwoFields
variable {T : Parameters} {s : Scale l 1 1}
    {G G₁ G₂ : JointSource l M} {L₂ : JointLift l M}
    {I J₀ : Type}

lemma complex_eval {I : Type} [AddCommMonoid I] (v : Value I) (F : YMCS.AbsoluteSeries.A I) (z : ℂ) :
    evaluate v (z • F) = z * evaluate v F := by
  change YMCS.Evaluation.value v _ = z * YMCS.Evaluation.value v F
  rw [YMCS.Evaluation.value,YMCS.Evaluation.value,← tsum_mul_left]
  exact tsum_congr fun m => by rw [complex_entry,smul_eq_mul,mul_left_comm]

lemma complex_subst (c : ℂ) (F : Series I) (Z : I → Series J₀) (b : ∀ i, ‖Z i‖ ≤ 1) :
    subst (c • F) Z = c • subst F Z := by
  rw [subst,subst,← (exists_action Z b F).1.tsum_const_smul]
  apply tsum_congr
  intro m
  rw [YMCS.AbsoluteComposition.block,YMCS.AbsoluteComposition.block,complex_entry,← smul_mul_assoc]
  have a (z : ℂ) : atom (0:J₀ →₀ ℕ) (c • z) = c • atom 0 z := by
    rw [atom,atom,← UniformSpace.Completion.coe_smul,AddMonoidAlgebra.smul_single]
  rw [a]

lemma inserted_affine (a b : YMCS.AnalyticHistory.Family (fine l M)) (z : ℂ)
    (h : ∀ i, ‖L₂ i‖ ≤ 1) :
    TwoFields.inserted (a+z • b) L₂ = TwoFields.inserted a L₂ + z • TwoFields.inserted b L₂ := by
  funext i
  have v (x y : Series (AngleSlot (fine l M))) :
      subst (x+y) L₂ = subst x L₂ + subst y L₂ :=
    map_add (YMCS.AbsoluteComposition.action L₂ h) x y
  rcases i with i|i|i
  · simp [TwoFields.inserted]
  · simp only [TwoFields.inserted,Sum.elim_inr,Sum.elim_inl,Pi.add_apply,Pi.smul_apply,v,
      complex_subst z _ L₂ h]
    apply YMCS.Degrees.same
    intro m
    simp only [TwoFields.strip_coeff,complex_entry,AbsoluteSeries.add]
    split <;> simp
  simp [TwoFields.inserted]

lemma exponent_affine (t : ℝ) (A B : JointSource l M)
    (u : Slot l M ⊕ AngleSlot M → ℂ) (hu : ∀ i, ‖u i‖ ≤ 1) (z : ℂ) :
    exponentAt (A + z • B) t u hu = exponentAt A t u hu + z*exponentAt B t u hu := by
  simp only [exponentAt,Pi.add_apply,Pi.smul_apply,map_add,complex_eval,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

end RegularCover
end Combined.Axial
end
end YMCS.Torus.Vacuum.Slice.Continuation
