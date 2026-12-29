import AxialLinear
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

open YMCS.RootCount YMCS.PhysicalRows

variable {U₁ U₂ : Array l M} {R₁ R₂ R₃ : JointSource l M}
  {T₂ : Parameters}

def polePart (U₁ : Array l M) := ∑ i, U₁ (.inl i)

lemma separate (F : Array l M) (hx : Propagation.Box x) :
    Slice.test F b x hx =
      (↑(b^2):ℂ)⁻¹ * evaluate (unitPoint x hx) (polePart F) +
      evaluate (unitPoint x hx) (regular F) := by
  rw [Slice.test,Fintype.sum_sum_type,regular,polePart,map_sum,map_sum,mul_sum]
  simp only [surplus,Sum.elim_inl,Sum.elim_inr,pow_zero,Complex.ofReal_one,inv_one,one_mul]

lemma mixed (r : fromDegree 2 (regular U₂) = regular U₂) :
    regular (mix U₁ U₂) = regular U₂ := by
  refine Eq.trans ?_ r
  apply YMCS.Degrees.same
  intro n
  by_cases u : 2 ≤ deg n <;>
    simp only [mix,regular,Sum.elim_inr,fromDegree,entry_finite,select_entry,u,if_true,if_false,sum_const_zero]

lemma separate_zero (F : Array l M) (hx : Propagation.Box x) :
    Slice.test F 0 x hx = evaluate (unitPoint x hx) (regular F) := by
  rw [separate]
  simp

lemma pole_only (F : Array l M) (hx : Propagation.Box x) :
    Slice.test (mix F 0) b x hx = Slice.test F b x hx - Slice.test F 0 x hx := by
  rw [separate_zero,separate,separate,add_sub_cancel_right,
    mixed (show fromDegree 2 (regular (0 : Array l M)) = regular 0 by
      simp only [regular,Pi.zero_apply,sum_const_zero]
      apply YMCS.Degrees.same
      intro n
      simp [fromDegree,select_entry,at_zero_entry])]
  simp only [regular,Pi.zero_apply,sum_const_zero,map_zero,add_zero]
  rfl

lemma separate_mix (r : fromDegree 2 (regular U₂) = regular U₂) (hx : Propagation.Box x) :
    Slice.test (mix U₁ U₂) b x hx =
      Slice.test (mix U₁ 0) b x hx + Slice.test U₂ 0 x hx := by
  rw [pole_only,separate_zero,separate_zero,separate,separate,mixed r,add_sub_cancel_right]
  rfl

open YMCS.OutputRow
variable [LinearOrder (Free l M)]
def sample (s : Scale l m H) (P : Parameters) (X : Modes l M) :=
  atSource s P (keep P univ X)

lemma boxed (a : Tuning s D T₁) (X : Modes l M) : Propagation.Box (sample s T₁ X) :=
  atSource_small s _ _ (kept _ univ X) a

lemma all_modes (a : Tuning s D T₁) (d : Anchored s D U₁)
    (X : Modes l M) : (∑' i, (vertices s U₁).term T₁ X i) =
      Slice.test U₁ T₁.t (sample s T₁ X) (boxed a X) := by
  refine Eq.trans ?_ (actual_exponent s d a (keep _ univ X) (kept _ _ _))
  exact tsum_congr fun i => by rw [YMCS.OutputRow.erase _ _ (physical_vertices s U₁),if_pos (subset_univ _)]

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
