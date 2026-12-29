import RelativeMotion
import InsertedFamily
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

def fixedCost (s₁ : Scale l m₁ H₁) (k₁ : ℤ) (R K : ℝ) :=
  max 2 (max (R + 3*R + max K (2*(3*R))/4) (Fermion.costAt s₁ k₁))

def packageRows (J : Site M → Series (Letter l M))
    (L : Site (fine l M) → Series (Letter l M)) (J₁ : Free l M → Series (Letter l M)) :
    TwoFields.Source l M (AngleSlot M) :=
  Sum.elim (Sum.elim 0 J) (Sum.elim L J₁)

def sources (A₀ : Frame.Chart) (B : Branch l M β τ A) (P : Background l M)
    (U : Joint l M) (X : Displacement l M) (T : Fields M) (V : SeriesMat l M)
    (t η z : ℝ) (L₁ : Site (fine l M) → Series (Letter l M)) :=
  packageRows (source P U T X (inserted A₀ T X V B η t z) t) L₁ (haar T V z)

include dis room bound e lt in
theorem Displaced.anchors (p : 1 ≤ R) :
    TwoFields.Anchors s₁ (TwoFields.corners l M) (fixedCost s₁ k₁ R K)
      (sources A₀ B P U X T V t η z L₁) := by
  have a := dis.prepared
  have m := a.use.positive
  have r : 0 < R := by linarith
  have u : 0 < ρ := m.trans_le lt
  have w : 0 ≤ max K (2*(3*R)) := le_trans (by positivity) (le_max_right _ _)
  have q₁ : 2 ≤ fixedCost s₁ k₁ R K := le_max_left _ _
  have y : classicalCost R K ρ t ≤ fixedCost s₁ k₁ R K := by
    refine le_trans ?_ ((le_max_left _ _).trans (le_max_right _ _))
    unfold classicalCost
    apply le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ m.le (lt.trans e)))
    gcongr _ + ?_ + ?_/4
    · exact mul_le_of_le_one_right (by positivity) e
    · exact mul_le_of_le_one_right w (pow_le_one₀ u.le e)
  constructor
  · rintro ((i|i)|j|j)
    · exact (zeroCost _).le.trans (le_trans (by norm_num) q₁)
    · exact (dis.price _ s₁.disk.data.pos.le A₁.same i).trans y
    · exact (bound.price j).trans ((le_max_right _ _).trans (le_max_right _ _))
    have g := a.haar_cost s₁.disk.data.pos.le A₁.same room.haar j
    refine g.trans (le_trans ?_ q₁)
    unfold radialRate
    linarith [pow_le_pow_left₀ (mul_nonneg a.use.noise (rate_pos _ _ _ _).le) room.haar 2]
  rintro ((i|i)|j|j) n f
  · exact map_zero (projection n)
  · change deg (TwoFields.high n) ≤ 2 at f
    change AbsoluteSeries.entry n (source _ _ _ _ _ _ _) = 0
    rw [source,AbsoluteSeries.scale,TwoFields.strip_coeff,if_neg (not_lt.mpr f),smul_zero]
  · exact bound.order _ _ f
  change deg (TwoFields.high n) ≤ 0 at f
  change AbsoluteSeries.entry n (haar T V z j) = 0
  rw [haar,TwoFields.strip_coeff,if_neg (not_lt.mpr f)]
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
