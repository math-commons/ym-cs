import AxialEven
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

variable {R₄ : JointSource l M} {F : LawIndex → JointSource l M}

variable {O : Op l M} {N₁ N₂ : YMCS.AnalyticHistory.Family (fine l M)}
  {D' : Domain (fine l M)} {Y₁ : Rows (fine l M)}

lemma scale_read (q : ℝ) (R₁ : JointSource l M) (hx : Propagation.Box x) :
    val (q • R₁) 0 x = (q:ℂ) * val R₁ 0 x := by
  rw [val_eq _ hx,val_eq _ hx]
  simp only [evaluateSource,TwoFields.exponentAt,Pi.smul_apply,map_smul,
    Complex.real_smul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

lemma scale_price (a : locked s K R₁) (b : |q| * K ≤ D) : locked s D (q • R₁) := by
  constructor
  · intro i
    rw [Pi.smul_apply,scaleCost]
    exact (mul_le_mul_of_nonneg_left (a.price i) (abs_nonneg q)).trans b
  · intro i n h
    rw [Pi.smul_apply,AbsoluteSeries.scale,a.starts _ _ h,smul_zero]

theorem inherited (v : frameAt B t V O) (p : ReadsPoint S 0 0)
    (lifted : LiftGerm B t z V L) (o : TestedRows s₁ B S V t z k R K R₁ L)
    (h : ∀ i, Scalar.value (N₁ i) 0 = 0) (inv : Invariant D' (t/2) N₁) (q : ℝ) :
    ∀ᶠ x in 𝓝 0, val (q • TwoFields.inserted N₁ L) 0 x = (q:ℂ) * sumAt N₁ (angle O t z x) := by
  obtain ⟨hw,W,d,_⟩ := o.reads.self_of_nhds zero_box
  have eq : injection (HighForm.root W.symm) z = injection O z :=
    funext fun x => (high_agrees (z := z) (x := x) hw _ d).symm.trans (v.2 z x)
  filter_upwards [(lifted D').self_of_nhds zero_box hw _ d,Propagation.boxes] with x a hx
  have r := o.restore 0 x zero_box hx N₁ D' inv _ (a hx) 0
  rw [at_origin p h,zero_add,angleAt,(fixed B t).1,center_one,eq] at r
  simp only [evaluateSource,TwoFields.exponent_add] at r
  rw [scale_read _ _ hx,val_eq _ hx]
  exact congrArg ((q:ℂ)* ·) (add_left_cancel r)

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
