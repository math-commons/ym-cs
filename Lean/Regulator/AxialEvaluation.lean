import AxialCost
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

namespace Axial
open TwoFields (Key toll Anchors)
open YMCS.Occurrence (power)
variable {s : Scale l m H} {I : Type} {p : I → Point (fine l M) 1}
  {G : TwoFields.Source l M I}

lemma killed (n : I →₀ ℕ) (h : n ≠ 0) : power 0 n = 0 := by
  obtain ⟨i,hi⟩ := Finsupp.support_nonempty_iff.mpr h
  exact Finset.prod_eq_zero hi (zero_pow (Finsupp.mem_support_iff.mp hi))

theorem evaluate_at (F : AbsoluteSeries.A (Key l M I))
    (hx : ∀ i, |x i| ≤ 1) (h : ∀ i, ‖TwoFields.combined x (0 : I → ℂ) i‖ ≤ 1) :
    evaluate (unitPoint x hx) (compress F) =
      evaluate (Occurrence.character _ h) F := by
  change (∑' n, power (fun j => (x j:ℂ)) n * entry n (compress F)) =
    ∑' n, power (TwoFields.combined x (0 : I → ℂ)) n * entry n F
  refine Eq.trans ?_ (inj.tsum_eq ?_)
  · refine tsum_congr fun n => ?_
    rw [read,TwoFields.combined,TwoFields.both_power,(split n).1,(split n).2]
    simp [Occurrence.power]
  · intro n hn
    by_cases e : TwoFields.low n = 0
    · refine ⟨TwoFields.high n,?_⟩
      apply Finsupp.sumFinsuppEquivProdFinsupp.injective
      rw [embed,Equiv.apply_symm_apply,← e]
      rfl
    exfalso
    apply hn
    dsimp only
    rw [TwoFields.combined,TwoFields.both_power,killed _ e,mul_zero,zero_mul]

def cut (G : TwoFields.Source l M I) := fun i => compress (G i)

lemma zero_box {I : Type} : ∀ i, |(0 : I → ℝ) i| ≤ 1 := by simp

theorem evaluation (F : JointSource l M) (hx : Propagation.Box x) :
    Slice.test (cut F) b x hx = evaluateSource F b 0 x zero_box hx := by
  unfold Slice.test evaluateSource TwoFields.exponentAt
  dsimp only
  refine Finset.sum_congr rfl fun i _ => congrArg ((↑(b^surplus i):ℂ)⁻¹ * ·) ?_
  have e : Conversion.coord (unitPoint (0 : AngleSlot M → ℝ) zero_box) = 0 := by
    funext j
    simp [Conversion.coord,unitPoint,Occurrence.point]
  simp only [e]
  exact evaluate_at (F i) hx _

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
