import ReadUnpacked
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

variable (w₀ : AngleSlot M → ℝ) (hw : Box w₀)
  (point : ∀ j, evaluate (unitPoint w₀ hw) (rawSeries B t η X j) =
               (selected B (atField t w₀) j.1 j.2:ℂ))
  (v : Space2 l M)

def pointAt (t η : ℝ) (u : AngleSlot M → ℝ) (v : Space2 l M) (i : Slot l M) :=
  displacement B t η u i +
  (η*t)⁻¹ * (turn (selected B (atField t u)) v - selected B (atField t u)) i.1 i.2

lemma starts : pointAt B t η u 0 = displacement B t η u := by
  funext i
  simp [pointAt,turn_origin]

lemma near_stationary :
    Tendsto (pointAt B t η u) (𝓝 0) (𝓝 (displacement B t η u)) := by
  rw [← starts]
  apply ContinuousAt.tendsto
  refine continuousAt_pi.mpr fun i => ?_
  have k := (smooth_turn (selected B (atField t u))).continuousAt
  exact continuousAt_const.add (continuousAt_const.mul
    (Complex.continuous_re.continuousAt.comp
      ((componentCL i.1 i.2).continuous.continuousAt.comp (k.sub continuousAt_const))))

include ht a in
theorem high_at :
    highField B η t u (pointAt B t η u v) = turn (selected B (atField t u)) v := by
  let b := selected B (atField t u)
  have e : vector (pointAt B t η u v) = vector (displacement B t η u) +
      (η*t)⁻¹ • (turn b v - b) := rfl
  rw [highField,e,smul_add,smul_inv_smul₀ (by positivity),← add_assoc]
  change highField B η t u (displacement B t η u) + _ = _
  rw [true_field B u ht a]
  exact add_sub_cancel _ _

include ht a point in
theorem stationary_value :
    evaluateReal (X i) w₀ = (displacement B t η w₀ i:ℂ) := by
  have y := point i
  rw [rawSeries,map_add,map_smul,line_read,← map_smul,← map_smul] at y
  change (response B (atField t w₀) i.1 i.2:ℂ) + _ = _ at y
  rw [eval_eq _ _ hw,displacement,Complex.ofReal_mul,Complex.ofReal_inv]
  have e : (↑(η*t) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  apply mul_left_cancel₀ e
  rw [mul_inv_cancel_left₀ e,← Complex.real_smul]
  change _ = ((selected B (atField t w₀) i.1 i.2 - response B (atField t w₀) i.1 i.2:ℝ):ℂ)
  rw [Complex.ofReal_sub]
  exact eq_sub_iff_add_eq'.mpr y
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
