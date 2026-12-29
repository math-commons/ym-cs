import JointAngles
import GaugeBall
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

variable (xf : Rows loc (rawMark l M) h.le (1/8) X)
  (hb : 0 < β) (tr : TrialIdentity B P U t η)

variable (ou₀ : ConversionAt Angular.undo t U₀)
  (cost : ∀ i, ‖P.angled i‖ ≤ 1)
  (vy : AngleSlot (fine l M) → ℝ)
  (reads : readsAngles P (enter t u)
    (pointAt B t η (enter t u) (injection O z x)) vy)

variable (D₂ : AnalyticHistory.Domain (fine l M)) (lo : LocalData B P G t η)

def angleAt (B : Branch l M β τ A) (t : ℝ) (w : AngleSlot M → ℝ) (y : Space2 l M) :=
  YMCS.Ward.Link.angular (t/2) (displace l M (B.center (lift (atField t w))) y.ofLp)

def anglePair (B : Branch l M β τ A) (P : Background l M) (D₂ : Domain (fine l M)) (t η : ℝ)
    (w : AngleSlot M → ℝ) (y : Space2 l M) :=
  ∃ u, readsAngles P w (pointAt B t η w y) u ∧
    Related D₂ (t/2) (YMCS.Ward.Link.angular (t/2) (lift (atField t u))) (angleAt B t w y)

include lo in
lemma trial_pair :
    ∀ᶠ z in 𝓝 (0 : Variables l M),
      ∃ u, readsAngles P z.1 z.2 u ∧ Related D₂ (t/2)
        (YMCS.Ward.Link.angular (t/2) (lift (atField t u)))
        (YMCS.Ward.Link.angular (t/2) (rawPoint (highField B η t z.1 z.2))) := by
  obtain ⟨v,a,b⟩ := lo
  have w : ∀ᶠ U in 𝓝 (1 : Field (fine l M)), U ∈ D₂.carrier ∧
     YMCS.Ward.Scalar.fitsUnit (YMCS.Ward.Link.angular (t/2) U) :=
    Filter.Eventually.and D₂.near (YMCS.Ward.Link.inside _)
  have f := lifting.comp ((small_field t).comp a)
  filter_upwards [b,f.eventually w,(small_fine B t η).eventually w] with z q e y
  obtain ⟨k,h⟩ := q.2.1
  refine ⟨_,q.1,e.2,y.2,k,_,y.1,?_,?_,rfl⟩
  · rw [← h]
    exact e.1
  rw [← h]

include lo ht a in
theorem displaced_pair :
    ∀ᶠ w in 𝓝 (0 : AngleSlot M → ℝ), ∀ᶠ y in 𝓝 (0 : Space2 l M),
      anglePair B P D₂ t η w y := by
  have f := (tendsto_id (x := 𝓝 (0:AngleSlot M → ℝ))).prodMk_nhds (approaching B t η)
  have u := small_field (M := M) t
  filter_upwards [f.eventually (trial_pair P G D₂ lo).eventually_nhds,
    u.eventually (selected_point B),
    u.eventually ((raw_tends.comp (selected_limit B)).eventually raw_recover.eventually_nhds)]
    with w g b v
  have q := (tendsto_const_nhds (x := w)).prodMk_nhds (near_stationary B w (t := t) (η := η))
  filter_upwards [q.eventually g,(at_displaced (rawPoint (selected B (atField t w)))).eventually v]
    with y p r
  obtain ⟨z,e,d⟩ := p
  refine ⟨z,e,?_⟩
  have a₁ := r (raw_tree (raw_tree_point (selected B (atField t w))) _)
  have k : rawPoint (highField B η t w (pointAt B t η w y)) =
      displace l M (B.center (lift (atField t w))) y.ofLp := by
    rw [high_at B w ht a,turn_raw,a₁,b]
  rw [angleAt,← k]
  exact d
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
