import AxialFourth
import AxialSpeed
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

variable {H₀ H₂ : YMCS.AnalyticHistory.Family M}
    {g : Update (fine l M) M} {C₂ C₃ : ℝ}
    [LinearOrder (Free l M)]

lemma price (a : locked s₂ D R₁) (r : TwoFields.Coarse.Ready s₂ D T₁)
    (p : ReadsPoint S 0 0) (u : ∀ i, Scalar.value (N₁ i) 0 = 0)
    (c : Accounts s₂.disk.data.pos (t/2) L₀ S N₁ (additionAt volume H₀ R₁ r) H₂) :
    (dropped S N₁ + (additionAt volume H₀ R₁ r).removed).re =
      (sumAt H₀ 0).re + Real.log ‖wholeMix s₂ R₁ T₁ 0‖ := by
  let f := additionAt volume H₀ R₁ r
  have w := c.1.proof.2 (unitPoint 0 zero_box)
  have e : sumAt f.rows 0 = 0 := sum_eq_zero fun i _ => c.1.proof.1.2.1 i
  change Complex.exp (f.removed + YMCS.AnalyticHistory.total f.rows (unitPoint 0 zero_box)) =
    (additionAt volume H₀ R₁ r).factor (unitPoint 0 zero_box) at w
  rw [unit_total _ zero_box,e,add_zero,history_factor a r H₀ zero_box] at w
  rw [at_center S _ p u,zero_add]
  change f.removed.re = _
  rw [← Real.log_exp f.removed.re,← Complex.norm_exp,w,norm_mul]
  have y : wholeMix s₂ R₁ T₁ 0 ≠ 0 :=
    (mul_ne_zero_iff.mp (w ▸ (show Complex.exp f.removed ≠ 0 from Complex.exp_ne_zero _))).2
  rw [Complex.norm_exp,Real.log_mul (Real.exp_pos _).ne' (norm_ne_zero_iff.mpr y),Real.log_exp]

abbrev Single (l : ℕ+) (M : Shape) :=
  YMCS.AnalyticHistory.Family (fine l M) → Addition M

def Check (s : Scale l m H) (B : Branch l M β τ A) (V : SeriesMat l M)
    (S : YMCS.AnalyticHistory.Map (fine l M) M) (P : Parameters)
    (D t L₀ T₀ : ℝ) (k j : ℤ) (det : YMCS.AnalyticHistory.Family M)
    (u : Single l M) :=
  ∀ {O}, frameAt B t V O → ReadsPoint S 0 0 →
    ∀ {x x'}, RealStored s.disk.data.pos (t/2) T₀ x →
      Accounts s.disk.data.pos (t/2) L₀ S x (u x) x' →
      ∃ G, locked s D G ∧ Represents B O t (scaleHigh s) k j x G ∧
        (increment S u x).re = (sumAt det 0).re + Real.log ‖wholeMix s G P 0‖

theorem check (a : TestedRows s₁ B S V t (scaleHigh s₂) k R K R₁ L)
    (b : TestedRows s₁ B S V t (scaleHigh s₂) j R K R₂ L)
    (c : TestedRows s₁ B S V t (scaleHigh s₂) 0 R K R₃ L)
    (lifted : LiftGerm B t (scaleHigh s₂) V L)
    (eq : s₂.r = s₁.r) (p : 0 ≤ T₀)
    (le : Combined.fixed s₁ k j R K ≤ C₁)
    (ready : TwoFields.Coarse.Ready s₂ (C₁ + T₀) T₁)
    (det : YMCS.AnalyticHistory.Family M) (L₀ : ℝ) :
    Check s₂ B V S T₁ (C₁ + T₀) t L₀ T₀ k j det
      (addIncoming volume det (joined R₁ R₂ R₃) L ready) := by
  rintro O w h x x' ⟨⟨fit,z₀,_⟩,D,v⟩ y
  have r := joint_cost eq a b c p fit
  have u : locked s₂ (C₁+T₀) (joined R₁ R₂ R₃ + TwoFields.inserted x L) :=
    ⟨fun i => (r.price i).trans (add_le_add_left le _),r.starts⟩
  unfold addIncoming at y
  refine ⟨_,u,?_,?_⟩
  case refine_2 =>
    rw [increment,addIncoming]
    exact price (H₀ := det) (L₀ := L₀) (t := t) u ready h z₀ y
  rw [join_once]
  exact read_pair w (a.feed x D lifted v) (b.feed x D lifted v) (c.feed x D lifted v) h z₀

end Axial
end Combined
end
end YMCS.Torus.Vacuum.Slice.Continuation
