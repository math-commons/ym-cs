import ClassicalSlice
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

variable (U₁ : AnalyticHistory.Map (fine l M) M)

variable (Z : SeriesMat l M)
  (cap : Reference P L D h R D₀ δ)
  (ok : Ready (3*R) D₀ (max K (2*(3*R))) ρ)
  (sm : R*ρ ≤ δ/2) (hl : 2 ≤ l.val)
  (c₁ : Carries h K ρ t β A G)
  (X₀ : Displacement l M)
  (st : ClosedStep H (adjusted P L ρ) (inherited (adjusted P L ρ).angled G)
    X X₀ h (3*R) D₀ K ρ)
  (lo : LocalData B (adjusted P L ρ) G t η)

variable (ch : Chosen l τ h D K R D₀ ρ m Λ D₁ E q)
  (cert : Certified B H h D R D₀ ρ t m Λ D₁ E q η (rawSeries B t η X) Z)
  (su : Allows A₀ l r D D₀ R E J₀ Λ q κ ρ)
  (flex : Flexible r P.angled X T U₀ U₁)
  (c₂ : ClassicalSlice B P U h R K ρ t η X)

def CompatibleMotion (r : ℝ) (L : Lift l M) (X : Displacement l M)
    (T : Fields M) (U : Fields (fine l M)) (S : AnalyticHistory.Map (fine l M) M)
    (N : Changes l M) :=
  ∀ {m H : ℝ} (a : Scale l m H), a.r ≤ r*(1/l.val) →
    TwoFields.accepts a (TwoFields.corners l M) (updated L X T U N) ∧
    ∀ v : InputValue M, TwoFields.agreesAtZero (updated L X T U N)
      (Conversion.coord v) (fun _ => v.le _) S v

structure Displaced (A₀ : Frame.Chart) (B : Branch l M β τ A)
    (H : Form (bare l M τ (normalizedAction β A) 1 1)) (P : Background l M)
    (U : Joint l M) (X : Displacement l M) (T : Fields M) (U₀ : Fields (fine l M))
    (U₁ : AnalyticHistory.Map (fine l M) M) (Z V : SeriesMat l M) (h : 0 < r)
    (D R K E J₀ ρ t η m Λ q z : ℝ) : Prop where
  prepared : Prepared A₀ h D R E J₀ Λ q t η z T (rawSeries B t η X) V
  accepts : CompatibleMotion r P.angled X T U₀ U₁ (inserted A₀ T X V B η t z)
  price : ∀ s, ∀ hs : 0 ≤ s, s ≤ r*(1/l.val) → ∀ j,
    cost (weightAt (l := l) hs j)
      (source P U T X (inserted A₀ T X V B η t z) t j) ≤ classicalCost R K ρ t
  physical : PhysicalSource B t m Λ z (movingForm H (rawSeries B t η X) Z) V
    (source P U T X (inserted A₀ T X V B η t z) t)

open YMCS.SpectralRows
def Supply (A₀ : Frame.Chart) (B : Branch l M β τ A)
    (H : Form (bare l M τ (normalizedAction β A) 1 1)) (P : Background l M)
    (U : Joint l M) (X : Displacement l M) (T : Fields M) (U₀ : Fields (fine l M))
    (U₁ : AnalyticHistory.Map (fine l M) M) (Z : SeriesMat l M) (h : 0 < r)
    (D R K E J₀ ρ t η m Λ q κ : ℝ) :=
  let S := movingForm H (rawSeries B t η X) Z
  ∃ V, RootSum Λ S V ∧ PositiveChart Λ (ratioAt q) S V ∧
    ∀ z, 0 ≤ z → z ≤ κ*t →
      Displaced A₀ B H P U X T U₀ U₁ Z V h D R K E J₀ ρ t η m Λ q z

include ch cert su it ds lt a flex c₂ in
theorem supplied : Supply A₀ B H P U X T U₀ U₁ Z h D R K E J₀ ρ t η m Λ q κ := by
  have k : 0 ≤ ratioAt q := by unfold ratioAt; have := ch.lo; positivity
  obtain ⟨V,y,d,rt,p⟩ := on_real_disk h.le B cert.spectrum ch.top k
  refine ⟨V,y,p,?_⟩
  intro z hz z₀
  have f : Prepared A₀ h D R E J₀ Λ q t η z T (rawSeries B t η X) V :=
    ⟨ds,it,su t ds.tiny lt η a cert.scale z hz z₀,cert.price,fun i =>
      (d i).trans (le_max_right _ _)⟩
  exact ⟨f,fun b => f.lifted P.angled U₀ X U₁ flex b,
    fun _ hs dr j => f.classical_cost hs dr c₂ j,
    f.physical P U c₂.shift c₂.positive c₂.trial cert.point rt⟩
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
