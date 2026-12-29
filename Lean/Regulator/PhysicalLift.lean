import GaugeReading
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

def LiftGerm (B : Branch l M β τ A) (t z : ℝ) (V : SeriesMat l M)
    (L : JointLift l M) :=
  ∀ D₂ : Domain (fine l M), ∀ᶠ u in 𝓝 (0 : AngleSlot M → ℝ), ∀ hu : Box u,
    ∀ hw : Box (enter t u), ∀ O : Op l M, Jacobian.read (unitPoint _ hw) V = mat O →
    ∀ᶠ x in 𝓝 (0 : Slot l M → ℝ), ∀ hx : Box x,
    ∃ v, Related D₂ (t/2) v (angleAt B t (enter t u) (injection O z x)) ∧
      ∀ i, evaluate (unitPoint _ (both u x hu hx)) (L i) = (v i:ℂ)

include g lo cost xf ou₀ in
theorem Prepared.lift_germ (cen : ReadsCenter B t (rawSeries B t η X)) :
    LiftGerm B t z V (motionMap A₀ B P.angled X T U₀ V t η z) := by
  intro D₂
  have c := enter_limit M t
  have p := displaced_pair P G g.use.positive g.use.unit D₂ lo
  filter_upwards [c.eventually cen,c.eventually p] with u y d hu hw O ev
  filter_upwards [(injection_small O z).eventually d] with x q hx
  obtain ⟨v,a,b⟩ := q
  exact ⟨_,b,g.angles P u x U₀ hu hx hw (y hw) O ev xf ou₀ cost v a⟩

variable {G₁ : JointSource l M} {L₂ : JointLift l M}
  {S : AnalyticHistory.Map (fine l M) M}
  (incoming : AnalyticHistory.Family (fine l M))

def sumAt (Y : AnalyticHistory.Family M) (u : AngleSlot M → ℝ) :=
  ∑ i, YMCS.Ward.Scalar.value (Y i) u

include hu hx in
theorem insert_value (v : AngleSlot (fine l M) → ℝ) (hv : Box v)
    (n : ∀ i, ‖L₂ i‖ ≤ 1)
    (e : ∀ i, evaluate (unitPoint _ (both u x hu hx)) (L₂ i) = (v i:ℂ)) :
    (∑ j, evaluateReal (subst (incoming j) L₂) (Sum.elim x u)) = sumAt incoming v := by
  refine sum_congr rfl fun j _ => ?_
  rw [apply_rows n _ hv e,eval_eq _ _ hv,← YMCS.Ward.Scalar.read _ _ hv]
  rfl
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
