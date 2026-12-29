import GermFactor
import CoarseTuning
open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series
open YMCS.AbsoluteSeries YMCS.AbsoluteComposition YMCS.Evaluation YMCS.MeanSeries
open YMCS.SpatialCost YMCS.RowSubstitution YMCS.ImplicitRows
namespace ScoreRows
variable {F : Space2 l M → ℝ} (W : Form F)
variable {r α D : ℝ} (hr : 0 ≤ r)

open YMCS.AnalyticHistory
variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) {σ t R K : ℝ}

open YMCS.Degrees YMCS.SeriesGradient YMCS.ClassicalTail
namespace Propagation
variable {ρ δ b E : ℝ} (h : 0 < r)

variable {η D₀ : ℝ} (P : Background l M) (U : Joint l M)
  (u : AngleSlot M → ℝ) (x : Slot l M → ℝ)
  (Y : Displacement l M)


variable (G : Dens (fine l M))

namespace Assembly
variable {c : ℝ} (L : Lift l M)

variable {θ : ℝ} (H : Form (bare l M τ (normalizedAction β A) 1 1))
  (old : Solved τ (fine l M) β C A)

variable {J : (AngleSlot (fine l M) → ℝ) → ℂ}
    (s : 0 < ρ) (e : ρ ≤ 1)

variable (p : 0 < σ) (u₀ : 64*σ ≤ 1)

namespace Moving
variable (i j k : Slot l M)

variable {m Λ D₁ q J₀ : ℝ}


open Conversion
variable (A₀ : Frame.Chart) {κ z s₀ d₀ : ℝ} (ht : 0 < t) (lt : t ≤ ρ)
  (a : 0 < η) (o : Window l r D D₀ R η)
  (j₀ : 0 ≤ J₀) (er : J₀*t ≤ 1)

variable (T : Fields M) (U₀ : Fields (fine l M))
  (it : ConversionAt Angular.test (t/2) T) (ou : ConversionAt Angular.undo t U₀)
  (ds : Disk t J₀)
  (X : Displacement l M) (V : SeriesMat l M)
  (noise : Budget A₀ l r D R E J₀ Λ q t η z)
  (rawBound : Rows loc (rawMark l M) hr (sizeAt l r D R E t) Y)
  (matrix : KernelRows.Rows (geo l M hr) V (rootRate l r Λ q))
  (hs : 0 ≤ s₀) (dr : s₀ ≤ r*(1/l.val))

variable {A₀ T X V h B}
  (g : Prepared A₀ h D R E J₀ Λ q t η z T (rawSeries B t η X) V)
  (hu : Box u) (hx : Box x)
  (hw : Box (enter t u))
  (point : ∀ j, evaluate (unitPoint (enter t u) hw) (rawSeries B t η X j) =
               (selected B (atField t (enter t u)) j.1 j.2:ℂ))
  (O : Op l M)
  (ev : Jacobian.read (unitPoint (enter t u) hw) V = mat O)

variable (k₁ : ℤ) {m₁ H₁ : ℝ} (s₁ : Scale l m₁ H₁)
  (X₀ : Displacement l M)

variable {s₁} (A₁ : Setup l r s₁)
  (room : Room A₁ D R E Λ q t z)
  (L₁ : Site (fine l M) → Series (Letter l M))

variable {P U U₀} {S : AnalyticHistory.Map (fine l M) M}
  {Z : SeriesMat l M}
  (dis : Displaced A₀ B H P U X T U₀ S Z V h D R K E J₀ ρ t η m Λ q z)
  (bound : RelativeBound s₁ k₁ L₁)
  (value : RelativeRows (η := η) (X := X) B t z k₁ V L₁)

variable (cen : ReadsCenter B t (rawSeries B t η X))

variable (s₂ : Scale l m₁ H₁) (eq : s₂.r = s₁.r)
  {G₁ : JointSource l M} {L₂ : JointLift l M}
  (ok : TestedRows s₁ B S V t z k₁ R K G₁ L₂)
  {C₁ : ℝ} (incoming : AnalyticHistory.Family (fine l M))
  (non : 0 ≤ C₁) (fit : AnalyticHistory.fits s₂.disk.data.pos incoming C₁)

theorem retune (a : Scale l m₁ H₁) {w : ℝ} (p : 0 < w) :
    ∃ s : Scale l m₁ H₁, s.r = a.r ∧ 0 < scaleHigh s ∧ scaleHigh s ≤ w := by
  obtain ⟨c,v,f⟩ := WilsonFree.recipe_exists a.recipe.pos
  let σ := min c (w/a.limit)
  have u := a.scale_pos
  have y : 0 < σ := lt_min v (by positivity)
  obtain ⟨t⟩ := f σ y (min_le_left _ _)
  obtain ⟨η,j⟩ := chart_size y
  let s : Scale l m₁ H₁ := ⟨a.α,a.decay,a.r,a.K,a.ρ,σ,η,a.disk,t,j,a.rate,a.outer⟩
  refine ⟨s,rfl,positive_high s,?_⟩
  exact (mul_le_mul_of_nonneg_left (show allowed s ≤ a.limit from min_le_left _ _) y.le).trans
    ((le_div_iff₀ u).mp (min_le_right _ _))

lemma rate_eq {I Y : Type} [PseudoMetricSpace Y] [Finite Y]
    {s v : ℝ} (a : s = v) (hs : 0 ≤ s) (hv : 0 ≤ v) (p : I → Y) (x : Y) :
    w p hs {x} = w p hv {x} := by subst v; rfl

variable {k₁ s₂}
include ok eq
lemma TestedRows.shifted :
    TwoFields.accepts s₂ (TwoFields.corners l M) L₂ := by
  intro i
  rw [rate_eq eq _ s₁.disk.data.pos.le]
  exact ok.lift i

lemma TestedRows.budget :
    TwoFields.Anchors s₂ (TwoFields.corners l M) (fixedCost s₁ k₁ R K) G₁ := by
  refine ⟨?_,ok.cost.starts⟩
  intro i
  rw [TwoFields.toll,rate_eq eq _ s₁.disk.data.pos.le]
  exact ok.cost.price i

include non fit in
theorem TestedRows.insertion :
    TwoFields.Anchors s₂ (TwoFields.corners l M) (fixedCost s₁ k₁ R K+C₁)
      (G₁ + TwoFields.inserted incoming L₂) :=
  TwoFields.add_sources s₂ (TwoFields.corners l M) (ok.budget eq)
    (TwoFields.inserted_bounds s₂ (TwoFields.corners l M) incoming L₂ fit non (ok.shifted eq))
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
