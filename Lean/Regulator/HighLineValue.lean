import HighLine
import JointValue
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

variable (u₁ : AngleSlot M → ℝ) (x₁ : Slot l M → ℝ) (hu : Box u) (hx : Box x)
  (hu₁ : Box u₁) (hx₁ : Box x₁)
  (F₁ : TwoFields.Source l M (AngleSlot M)) (b₁ : ℝ)
open YMCS.RootCount HighLine

def sourceLine : Series Unit :=
  NormedSpace.exp (∑ i, atom 0 (↑(b₁^surplus i):ℂ)⁻¹ * subst (F₁ i) (HighLine.line x u))

lemma source_line_value (a : Unit → ℝ) (ha : Box a) :
    evaluate (unitPoint a ha) (sourceLine u x F₁ b₁) =
    Complex.exp (evaluateSource F₁ b₁ u (a () • x) hu (HighLine.scaled x hx a ha)) := by
  have e := joint_equality u _ hu (HighLine.scaled x hx a ha)
  unfold TwoFields.point at e
  unfold sourceLine
  rw [show ∀ Z : Series Unit, evaluate (unitPoint a ha) (NormedSpace.exp Z) =
        Complex.exp (evaluate (unitPoint a ha) Z) from fun Z => exponential _ Z]
  congr 1
  rw [map_sum]
  simp only [evaluateSource,TwoFields.exponentAt,e]
  apply sum_congr rfl
  intro i _
  rw [map_mul,HighLine.along x u hx hu a ha]
  congr 1
  change Evaluation.test _ (atom 0 _) = _
  rw [basis_eval,(unitPoint a ha).zero,one_mul]

theorem continue_source
    (g : ∀ᶠ a : ℝ in 𝓝 0, ∀ p : Box (a • x), ∀ q : Box (a • x₁),
      Complex.exp (evaluateSource F₁ b₁ u (a • x) hu p) =
      Complex.exp (evaluateSource F₁ b₁ u₁ (a • x₁) hu₁ q)) :
    Complex.exp (evaluateSource F₁ b₁ u x hu hx) =
    Complex.exp (evaluateSource F₁ b₁ u₁ x₁ hu₁ hx₁) := by
  have t : Tendsto (fun a : Unit → ℝ => a ()) (𝓝 0) (𝓝 0) := (continuous_apply ()).tendsto _
  have e : sourceLine u x F₁ b₁ = sourceLine u₁ x₁ F₁ b₁ := by
    apply germ_ext
    filter_upwards [t.eventually g] with a y ha
    rw [source_line_value u x hu hx,source_line_value u₁ x₁ hu₁ hx₁]
    apply y
  have p : Box (1 : Unit → ℝ) := by intro i; simp
  have d := congrArg (evaluate (unitPoint _ p)) e
  rw [source_line_value u x hu hx,source_line_value u₁ x₁ hu₁ hx₁] at d
  simpa only [Pi.one_apply,one_smul] using d
end Moving
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
