import ActualContrast
set_option autoImplicit false
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice.Continuation
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape} {β τ : ℝ}
    {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
variable {r b t σ q d : ℝ}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows ScoreRows
open YMCS.SeriesGradient
variable {B : Branch l M β τ A} {a₁ : ℝ} {hr : 0 ≤ a₁}
  {X : Slot l M → OutputSeries M}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
variable {ρ y K D : ℝ}

open Propagation.Assembly Propagation.Assembly.Moving
open YMCS.AnalyticHistory Conversion
variable {z : ℝ} {Y : Displacement l M} {V Z : SeriesMat l M}
  {L : JointLift l M} {u : AngleSlot M → ℝ} {x : Slot l M → ℝ}

variable {m H α Λ δ ε : ℝ} {P : Field (fine l M) → ℝ} {Q : Field M → ℝ}
    {E : Branch l M β τ P}

open Comparison Comparison.Window
open MeasureTheory Angular
open Forest (Profile LawIndex component)
variable {J : Laws (fine l M)} {T : Profile (fine l M)} {W₀ : Comparison.Window l M}

variable {m₁ H₁ : ℝ} {s₁ s₂ : Scale l m₁ H₁} {R : ℝ}
  {S : YMCS.AnalyticHistory.Map (fine l M) M}
  {h : 0 < r} {D₀ δ₀ J₀ D₁ D₂ μ ν θ : ℝ}
open Propagation.Assembly.Moving.Sequence (Level Prefix Coupled Sub)

open YMCS.Ward YMCS.Vertices
open Propagation.Assembly.Moving.Sequence
open Retained
variable {A₀ : Frame.Chart} {v w : Level} {U U' : Sub v w} {n : ℕ}
  {k : ℤ} {cuts : ℕ → ℝ} {N : Shape} {β₀ d₀ ξ L₀ T₀ : ℝ} {T₁ : Parameters}

namespace Combined
variable {j : ℤ} {C₁ : ℝ}

open TwoFields.Coarse (rawHigh highPrice trimRows)

def centered (H : Rows M) : Rows M := fun i => trimRows (H i)

lemma read_trim (X : YMCS.AnalyticHistory.Family M) (hu : Propagation.Box u) :
    sumAt (trimRows X) u = sumAt X u - sumAt X 0 := by
  unfold sumAt
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [Scalar.at_zero,eq_sub_iff_add_eq,add_comm,← Scalar.read _ _ hu,← Scalar.read _ _ hu]
  exact test_trim _ _

lemma centered_eval (H : Rows M) (hu : Propagation.Box u) :
    discrepancy (centered H) u = discrepancy H u - discrepancy H 0 := by
  simp only [discrepancy,centered,read_trim _ hu,delta,Complex.sub_re]
  ring

lemma centered_ok {H : Rows M} (p : LowCost h t b H) (i : LawIndex) :
    RealStored h (t/2) b (centered H i) := by
  obtain ⟨w,D,g⟩ := p i
  refine ⟨⟨fun y => (YMCS.AnalyticHistory.no_loss _ _).trans (w y),
    fun y => Scalar.centered_trim _,g.germ⟩,D,g⟩

lemma at_zero_output (hs : 0 < r) {g : Update M N} {x : Rows M}
    (inv : ∀ i, YMCS.AnalyticHistory.IntegralRow hs (t/2) L₀ (g i (x i)).rows
      (g i (x i)).removed (g i (x i)).factor) :
    discrepancy (output g x) 0 = 0 :=
  zero_discrepancy fun i => (inv i).proof.1.2.1

variable {W : YMCS.AnalyticHistory.Map M N} {g : Update M N}
  {x₁ : Rows M} {x₂ H₃ : Rows N}

/-- Exact value of the scalar and the centered recurrence at the same step. -/
theorem separate (p : 0 < t) (access : Accessible W t)
    (old : ∀ i, RealStored h (t/2) T₀ (x₁ i))
    (acc : ∀ i, Accounts h (t/2) L₀ W (x₁ i) (g i (x₁ i)) (x₂ i))
    (small : ∀ᶠ u in 𝓝 (0 : AngleSlot N → ℝ),
      delta (constants g x₁) + discrepancy (output g x₁) u = discrepancy H₃ u) :
    delta (fun i => increment W (g i) (x₁ i)) = discrepancy H₃ 0 ∧
      ∀ᶠ u in 𝓝 (0 : AngleSlot N → ℝ),
        discrepancy (output g x₁) u = discrepancy (centered H₃) u := by
  have q (i) : dropped W (x₁ i) = 0 :=
    at_center W _ (access.fixes p) (old i).1.2.1
  have z := small.self_of_nhds
  rw [at_zero_output h (fun i => (acc i).1),add_zero] at z
  refine ⟨by simp only [increment,q,zero_add]; exact z,?_⟩
  filter_upwards [small,Propagation.boxes] with u e hu
  rw [centered_eval _ hu,← e,z,add_sub_cancel_left]

end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
