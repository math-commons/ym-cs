import MotionDeterminant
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


namespace Fermion

variable {m₁ H₁ : ℝ} (s₁ : Scale l m₁ H₁)
  {F₀ : Axis → Series Axis} {b₁ : ℝ}
  (d : ScoreRows.Recipe (s₁.σ/2) b₁ F₀) (hb : 0 < b₁)
  (X Y₁ : Frame.Motion l M) (k₁ : ℤ)
  {N : WilsonFree.Coeff (fine l M) (Letter l M)}
  (pvt : WilsonFree.Pivot (Conversion.mix l M) s₁.r s₁.K s₁.recipe (angles b₁ F₀ X) N)
  (xi : Rows (markAt l M) (Conversion.mix l M) s₁.disk.data.pos.le b₁ X)
  (yi : Rows (markAt l M) (Conversion.mix l M) s₁.disk.data.pos.le (s₁.σ/2) Y₁)
  (v : Value (Letter l M →₀ ℕ)) (real : WilsonFree.RealPoint v)
  (y y₀ : Space2 l M)
  (ex : ∀ j, evaluate v (X j) = (y j.1 j.2:ℂ))
  (ey : ∀ j, evaluate v (Y₁ j) = (y₀ j.1 j.2:ℂ))

variable (hu : Box u) (hx : Box x)
  (ex₀ : ∀ j, evaluate (unitPoint _ (both u x hu hx)) (X j) = (y j.1 j.2:ℂ))
  (ey₀ : ∀ j, evaluate (unitPoint _ (both u x hu hx)) (Y₁ j) = (y₀ j.1 j.2:ℂ))

include pvt xi yi hb d ex₀ ey₀ in
theorem eval_logs :
    determinant k₁ (rawPoint y) ≠ 0 ∧
    determinant k₁ (displace l M (rawPoint y) y₀.ofLp) ≠ 0 ∧
    Complex.exp (mixedValue (logs s₁ X Y₁ k₁ b₁ F₀ N) x u) =
      determinant k₁ (displace l M (rawPoint y) y₀.ofLp) / determinant k₁ (rawPoint y) := by
  simp only [mixedValue,eval_eq _ _ (both u x hu hx)]
  exact read_logs s₁ d hb X Y₁ k₁ pvt xi yi _ (WilsonFree.unit_real _ _) y y₀ ex₀ ey₀

def rows (b₁ : ℝ) (F₀ : Axis → Series Axis)
    (N : WilsonFree.Coeff (fine l M) (Letter l M)) (i : Site (fine l M)) :=
  TwoFields.strip 0 (logs s₁ X Y₁ k₁ b₁ F₀ N i)

include pvt yi in
lemma price (i : Site (fine l M)) :
    cost (w (Conversion.mix l M) s₁.disk.data.pos.le {locate i})
      (rows s₁ X Y₁ k₁ b₁ F₀ N i) ≤ costAt s₁ k₁ :=
  (TwoFields.strip_bound _ _ _).trans (cost_row s₁ X Y₁ k₁ pvt yi i)

lemma at_rest :
    displace l M (rawPoint y) (0 : Space2 l M).ofLp = rawPoint y := by
  funext j
  rw [displace]
  split
  · rfl
  change Colour.move 0 * _ = _
  rw [Colour.move_zero,one_mul]

include pvt xi yi hb d ex₀ ey₀ in
theorem value
    (xc : ∀ j, evaluate (unitPoint _ (both u 0 hu (by simp [Box]))) (X j) = (y j.1 j.2:ℂ))
    (yc : ∀ j, evaluate (unitPoint _ (both u 0 hu (by simp [Box]))) (Y₁ j) = 0) :
    determinant k₁ (rawPoint y) ≠ 0 ∧
    determinant k₁ (displace l M (rawPoint y) y₀.ofLp) ≠ 0 ∧
    Complex.exp (mixedValue (rows s₁ X Y₁ k₁ b₁ F₀ N) x u) =
      determinant k₁ (displace l M (rawPoint y) y₀.ofLp) / determinant k₁ (rawPoint y) := by
  have g := eval_logs u x s₁ d hb X Y₁ k₁ pvt xi yi y y₀ hu hx ex₀ ey₀
  have a := (eval_logs u 0 s₁ d hb X Y₁ k₁ pvt xi yi y 0 hu (by simp [Box])
    xc (fun j => by simp [yc])).2.2
  rw [at_rest,div_self g.1] at a
  unfold rows
  rw [strip_zero u x hu hx,Complex.exp_sub,a,div_one]
  exact g
end Fermion
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
