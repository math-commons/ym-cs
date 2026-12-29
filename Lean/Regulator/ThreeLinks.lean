import CommonInputs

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


namespace Smoothing

abbrev Index := Axis × Axis
abbrev Triple := Index → ℝ

def part (j : Axis) (v : Triple) (k : Axis) := v (j,k)

def product (v : Triple) : SU :=
  link (part 0 v) * link (part 1 v) * (link (part 2 v))⁻¹

def slope (v : Triple) := part 0 v + part 1 v - part 2 v
def component (k : Axis) (v : Triple) : ℂ := Angular.get (product v) k

lemma part_zero (j : Axis) : part j 0 = 0 := rfl

lemma product_zero : product 0 = 1 := by
  simp [product,part_zero,link_regular.2.1]

lemma part_regular (j : Axis) : ContDiffAt ℝ ω (part j) 0 :=
  contDiffAt_pi.mpr (fun k => contDiffAt_pi.mp contDiffAt_id (j,k))

lemma regular (j : Axis) : LinkAt (fun v => link (part j v)) 0 := by
  intro i k
  exact (link_regular.1 i k).comp (f := part j) (0:Triple) (part_regular j)

lemma product_regular : LinkAt product 0 :=
  ((regular 0).mul (regular 1)).mul (regular 2).rev

theorem smooth (k : Axis) : ContDiffAt ℝ ω (component k) 0 :=
  Germ.cx (contDiffAt_pi.mp (Angular.get_at product_regular product_zero) k)

lemma vanish (k : Axis) : component k 0 = 0 := by
  simp [component,product_zero,Angular.get_one]

lemma near : Tendsto product (𝓝 0) (𝓝 1) := by
  have t (j : Axis) : Tendsto (fun x => link (part j x)) (𝓝 0) (𝓝 1) :=
    link_regular.2.2.comp (part_regular j).continuousAt.tendsto
  simpa using! ((t 0).mul (t 1)).mul (t 2).inv

lemma jet (v : Axis → ℝ) :
    Prediction.Jet (fun t : ℝ => (link (t • v)).val) (algebra v) := by
  exact Prediction.normalize (line_direction (x := fun t : ℝ => t • v)
    (zero_smul _ _) (hasDerivAt_pi.mp (ray_linear v))) (trace_algebra v) (fun _ => (1:SU).val)

lemma slope_sum (v : Triple) :
    algebra (slope v) = algebra (part 0 v) + algebra (part 1 v) + -algebra (part 2 v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [slope,algebra] <;> ring

theorem product_jet (v : Triple) :
    Prediction.Jet (fun t : ℝ => (product (t • v)).val) (algebra (slope v)) := by
  rw [slope_sum]
  exact Prediction.prod (Prediction.prod (jet _) (jet _))
    (Prediction.inverse (g := fun t : ℝ => link (t • part 2 v)) (jet _))

end Smoothing
end Assembly
end Propagation

end ScoreRows
end
end YMCS.Torus.Vacuum.Slice
