import CommonMotion
import HighJacobian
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

variable (small : z*rootRate l r Λ q ≤ 1/4) (j₀ : Free l M)

def squared (T : Fields M) (V : SeriesMat l M) (z : ℝ) (j : Free l M) :=
  ∑ i : Axis, (gaussian T V z (j,i))^2

def haar (T : Fields M) (V : SeriesMat l M) (z : ℝ) (j : Free l M) :=
  TwoFields.strip 0 (Radial.jac (squared T V z j))

def radialRate (l : ℕ+) (r Λ q z : ℝ) := 3*(z*rootRate l r Λ q)^2

include dr g in
lemma Prepared.square_cost :
    cost (w (mix l M) hs {locate j₀.val.1}) (squared T V z j₀) ≤ radialRate l r Λ q z := by
  rw [squared]
  refine (sumCost _ _ _).trans ((sum_le_sum fun i _ => Radial.raise _ _ _
    (g.gaussian_cost hs dr (j₀,i)) (mul_nonneg g.use.noise (rate_pos _ _ _ _).le) 2).trans_eq ?_)
  simp [Axis,radialRate]

include dr g small in
lemma Prepared.radial :
    let F := Radial.jac (squared T V z j₀)
    cost (w (mix l M) hs {locate j₀.val.1}) F ≤ 8*radialRate l r Λ q z ∧
    ∀ (v : Value (Letter l M →₀ ℕ)) (y : ℝ), evaluate v (squared T V z j₀) = (y:ℂ)^2 →
      Complex.exp (evaluate v F) = ↑((Radial.sinc y)^2) := by
  have e := pow_le_pow_left₀ (mul_nonneg g.use.noise (rate_pos _ _ _ _).le) small 2
  exact Radial.jac_bound _ _ _ (g.square_cost hs dr j₀)
    (by unfold radialRate; positivity) (by unfold radialRate; linarith)

include dr g small in
theorem Prepared.haar_cost :
    cost (w (mix l M) hs {locate j₀.val.1}) (haar T V z j₀) ≤ 8*radialRate l r Λ q z :=
  (TwoFields.strip_bound _ _ _).trans (g.radial hs dr small j₀).1

include g ev in
lemma Prepared.square_eval :
    evaluate (unitPoint _ (both u x hu hx)) (squared T V z j₀) =
      (‖injection O z x j₀‖:ℂ)^2 := by
  have e := fun j => read_gaussian (z := z) h.le u x j (le_refl 0) (by positivity)
    T V g.entry g.front hu hx hw O ev
  rw [squared,← Complex.ofReal_pow,EuclideanSpace.norm_sq_eq]
  simp only [map_sum,map_pow,e,Real.norm_eq_abs,sq_abs,Complex.ofReal_sum,Complex.ofReal_pow]
  rfl
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
