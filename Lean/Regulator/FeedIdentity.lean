import PhysicalLift
import InsertedPairs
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

variable (D₂ : AnalyticHistory.Domain (fine l M))
  (lifted : LiftGerm B t z V L₂)
  (inv : AnalyticHistory.Invariant D₂ (t/2) incoming)

variable {k₁}
include ok inv in
theorem TestedRows.restore (y : AngleSlot (fine l M) → ℝ)
    (rel : ∃ v, Related D₂ (t/2) v y ∧
      ∀ i, evaluate (unitPoint _ (both u x hu hx)) (L₂ i) = (v i:ℂ)) (b : ℝ) :
    oldAt S incoming (unitPoint u hu) +
      evaluateSource (G₁ + TwoFields.inserted incoming L₂) b u x hu hx =
      evaluateSource G₁ b u x hu hx + sumAt incoming y := by
  obtain ⟨v,a,e⟩ := rel
  have d := ok.lift
  have f := TwoFields.restore_integrand s₁ (TwoFields.corners l M) G₁ incoming L₂ d x
    (Conversion.coord (unitPoint u hu)) hx (fun _ => (unitPoint u hu).le _)
    S (unitPoint u hu) b (ok.old _)
  refine f.trans ?_
  congr 1
  rw [joint_equality]
  exact (TwoFields.pull_real s₁ _ incoming L₂ d _ v a.1 e).trans
    (sum_congr rfl (fun _ _ => inv _ _ a _))

def RepresentsFeed (B : Branch l M β τ A) (t z : ℝ) (k₁ : ℤ) (V : SeriesMat l M)
    (S : AnalyticHistory.Map (fine l M) M) (G₁ : JointSource l M)
    (incoming : AnalyticHistory.Family (fine l M)) :=
  ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u, ∃ hw : Box (enter t u),
    ∃ W : Form (leftAction B (atField t (enter t u))),
    Jacobian.read (unitPoint _ hw) V = mat (HighForm.root W.symm) ∧
    ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ), ∀ hx : Box x, ∀ b,
      Complex.exp (oldAt S incoming (unitPoint u hu) + evaluateSource G₁ b u x hu hx) =
        let a := atField t (enter t u)
        let O := HighForm.root W.symm
        physicalFactor (leftAction B a) k₁ (B.center (lift a)) b z O x *
          Complex.exp (sumAt incoming (angleAt B t (enter t u) (injection O z x)))

include ok inv lifted in
theorem TestedRows.feed :
    RepresentsFeed B t z k₁ V S (G₁ + TwoFields.inserted incoming L₂) incoming := by
  filter_upwards [ok.reads,lifted D₂] with u a e hu
  obtain ⟨hw,W,b,p⟩ := a hu
  refine ⟨hw,W,b,?_⟩
  filter_upwards [p,e hu hw _ b] with x f g hx c
  rw [ok.restore u x hu hx incoming D₂ inv _ (g hx) c,Complex.exp_add,f hx]
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
