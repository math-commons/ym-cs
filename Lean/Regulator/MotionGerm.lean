import MotionReading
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

def AtTurn (B : Branch l M β τ A) (P : Background l M) (U : Joint l M) (t η : ℝ)
    (w : AngleSlot M → ℝ) :=
  ∀ᶠ v in 𝓝 (0 : Space2 l M),
    combinedAt P U w (pointAt B t η w v) =
      ((t^2)⁻¹ * leftAction B (atField t w) v:ℝ)

include hb ht a tr in
theorem turn_germ : ∀ᶠ w in 𝓝 (0 : AngleSlot M → ℝ), AtTurn B P U t η w := by
  have f := (tendsto_id (x := 𝓝 (0:AngleSlot M → ℝ))).prodMk_nhds (approaching B t η)
  filter_upwards [f.eventually tr.eventually_nhds,(small_field t).eventually (chart B hb)]
    with w g b
  have q := (tendsto_const_nhds (x := w)).prodMk_nhds (near_stationary B w (t := t) (η := η))
  filter_upwards [q.eventually g,b] with v y e
  change combinedAt P U w (pointAt B t η w v) = trial B t η w (pointAt B t η w v) at y
  rw [y,trial,view,high_at B w ht a,e]
  rfl

def injection (O : Op l M) (z : ℝ) (x : Slot l M → ℝ) := z • O (vector x)

lemma injection_scale (b : ℝ) :
    injection O z (b • x) = b • injection O z x := by
  rw [injection,injection,show vector (b • x) = b • vector x from rfl,map_smul,smul_comm]

lemma injection_small (z : ℝ) :
    Tendsto (injection O z) (𝓝 0) (𝓝 0) := by
  let f : (Slot l M → ℝ) →ₗ[ℝ] Space2 l M := {
    toFun := injection O z
    map_add' := fun x y => by
      rw [injection,show vector (x+y) = vector x + vector y from rfl,map_add,smul_add]; rfl
    map_smul' := fun b x => injection_scale x O b }
  simpa only [map_zero] using! f.continuous_of_finiteDimensional.tendsto 0

def energyGerm (F : Space2 l M → ℝ) (t : ℝ) (O : Op l M) (z : ℝ)
    (u : AngleSlot M → ℝ) (G₀ : Series (Letter l M)) (c : ℂ) :=
  ∀ᶠ x : Slot l M → ℝ in 𝓝 0,
    evaluateReal G₀ (Sum.elim x u) = (((t^2)⁻¹ * F (injection O z x):ℝ):ℂ) - c

include xf g point ev hu in
theorem Prepared.germ (c : AtTurn B P U t η (enter t u)) :
    energyGerm (leftAction B (atField t (enter t u))) t O z u
      (fullRow P U T X (inserted A₀ T X V B η t z)) (SeriesGradient.total P.low (enter t u)) := by
  have d : 0 ≤ r*(1/l.val) := by positivity
  have k := g.price_at (le_refl 0) d
  filter_upwards [boxes,(injection_small O z).eventually c] with x hx e
  refine (read_energy h.le P U u x T X (le_refl 0) d _ xf g.conversion k hu hx _ _
    (g.read u x hu hx hw point O ev) hw).trans (congrArg (· - SeriesGradient.total P.low _) e)
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
