import AxialLabels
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

def even (G : JointSource l M) : Prop :=
  ∀ i : Slot l M, ∀ᶠ t in YMCS.Ward.line,
    response G 0 0 (t • Scalar.basis i) = response G 0 0 (t • -Scalar.basis i)

def regular (U₁ : Array l M) := ∑ i, U₁ (.inr i)

lemma regular_read (F : JointSource l M) (hx : Propagation.Box x) :
    Scalar.value (regular (cut F)) x = evaluateSource F 0 0 x zero_box hx := by
  rw [← evaluation, ← unit_reading _ _ hx, regular, map_sum]
  simp only [Slice.test, Fintype.sum_sum_type, surplus, Sum.elim_inl,
    Sum.elim_inr, pow_zero, Complex.ofReal_one, inv_one, one_mul, zero_pow
      (by decide : (2:ℕ) ≠ 0), Complex.ofReal_zero,_root_.inv_zero, zero_mul, sum_const_zero, zero_add]

theorem remove (b : Anchored s D (cut R₁)) (r : even R₁) :
    fromDegree 2 (regular (cut R₁)) = regular (cut R₁) := by
  let F := regular (cut R₁)
  have z : entry 0 F = 0 := by
    rw [show F = regular (cut R₁) from rfl,regular,entry_finite]
    exact sum_eq_zero fun i _ => b.starts _ _ (by simp [deg,slots])
  have e : Scalar.Reversible F := by
    intro j
    have a : ∀ i, |Scalar.basis j i| ≤ 1 := fun _ => by unfold Scalar.basis; split <;> simp
    have d : ∀ i, |(-Scalar.basis j) i| ≤ 1 := fun i => by simpa using a i
    refine ⟨fun _ => Scalar.basis j,tendsto_const_nhds,?_⟩
    filter_upwards [ray_small F z _ a,ray_small F z _ d,r j,
      approach.abs.eventually (gt_mem_nhds (show |(0:ℝ)| < 1 by simp))] with t h c g ht
    rw [response_eq zero_box (YMCS.Degrees.inside _ a (le_of_lt ht)),
        response_eq zero_box (YMCS.Degrees.inside _ d (le_of_lt ht)),
        ← regular_read,← regular_read] at g
    have u := YMCS.RootSplit.branch h c
    rw [Complex.exp_sub,g,div_self (Complex.exp_ne_zero _),Complex.log_one] at u
    exact sub_eq_zero.mp u.symm
  have k : Scalar.value F 0 = 0 := (Scalar.at_zero F).trans z
  apply YMCS.Degrees.same
  intro n
  rw [fromDegree,select_entry]
  split
  · rfl
  next g => exact (Scalar.absent F k e n (lt_of_not_ge g)).symm

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
