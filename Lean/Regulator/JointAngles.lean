import RepriceMotion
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

include g xf point ev hu hx ou₀ cost reads in
theorem Prepared.angles (i : AngleSlot (fine l M)) :
    evaluate (unitPoint _ (both u x hu hx)) (motionMap A₀ B P.angled X T U₀ V t η z i) =
      (YMCS.Ward.Link.angular (t/2) (lift (atField t vy)) i:ℂ) := by
  let N := inserted A₀ T X V B η t z
  let y := pointAt B t η (enter t u) (injection O z x)
  let k := le_refl (0:ℝ)
  have d : 0 ≤ r*(1/l.val) := by positivity
  have c := g.price_at k d
  have e := g.read u x hu hx hw point O ev
  have a := read_small h.le u x T X k d N xf g.conversion c hu hx y _ e
  have b := box_arg _ _ hw a
  have r₁ : ∀ i, ‖trialRows X T N i‖ ≤ 1 :=
    fun j => (row_norm _ _ _ _ (compact_price h.le T X k d N xf g.conversion c) j).trans
      (by norm_num)
  have v := both u x hu hx
  have e₁ := read_compact u x T X N hu hx y _ e
  have q := apply_rows r₁ v (Degrees.inside _ b (x := 1/4) (by norm_num)) e₁
  have w (j) : evaluate (unitPoint _ v) (rawRows P.angled X T N j) = (vy j:ℂ) := by
    rw [rawRows,← eval_eq,q,reads]
  have n (j) : ‖rawRows P.angled X T N j‖ ≤ 1 :=
    ((exists_action _ r₁ _).2).trans (cost j)
  have hv : Box vy := by
    intro j
    have u : ‖evaluate (unitPoint _ v) (rawRows P.angled X T N j)‖ ≤ 1 :=
      (contract _ _).trans (n j)
    rwa [w,Complex.norm_real,Real.norm_eq_abs] at u
  have f := apply_rows n v hv w (U₀ i)
  rw [eval_eq _ _ v,eval_eq _ _ hv,ou₀ _ hv] at f
  change evaluate (unitPoint _ v) (updated P.angled X T U₀ N i) = _
  rw [updated,map_smul,map_add,w,f,radial_read g.use.positive g.disk.angular vy hv,
    Complex.real_smul,Complex.ofReal_mul,Complex.ofReal_add]
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
