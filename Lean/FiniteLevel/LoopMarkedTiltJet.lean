import LoopMarkedClosedJet
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# Differentiating the principal tilt logarithm without global smallness
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory Metric
open scoped Topology Classical
namespace YMCS.Torus.WilsonLoop.Marked.Ball
open YMCS.Triple YMCS.Torus.Vacuum
variable {r : ℝ} (hr : 0 < r)
variable {ι : Type} [Fintype ι]
open Cells Slice Slice.Continuation Comparison
open YMCS.MeanSeries YMCS.Ward.Path
variable {l : ℕ+} {M : Shape} {β τ t b ε δ : ℝ} {A : Field (fine l M) → ℝ}
    {E : Branch l M β τ A}
variable {m H m₀ H₀ R K : ℝ} {s₀ s : Scale l m H}
    {A₀ : Field (fine l M) → ℝ} {E₀ : Branch l M β τ A₀} {W₀ : Comparison.Window l M}
    (mv : Move s₀ s R K t b ε δ E₀ E W₀)
variable {G : Field (fine l M) → ℂ} (adm : Slice.Admitted G)
variable {D f : (ι → T) → ℂ} (nz : partition r D ≠ 0)
    (hc : Continuous f) (bd : ∀ X, ‖f X‖ ≤ 2)

def transfer (r : ℝ) (D f : (ι → T) → ℂ) (z : ℝ) := partition r (twist D f z)

def logTilt (r : ℝ) (D f : (ι → T) → ℂ) (z : ℝ) :=
  Complex.log (transfer r D f z / partition r D)

omit [Fintype ι] in
lemma zeroTwist : twist D f 0 = D := by funext X; simp [twist]

lemma at_zero : transfer r D f 0 = partition r D := by
  simp [transfer,zeroTwist]

include nz hc bd

lemma differentiate :
    HasDerivAt (transfer r D f) (partition r (fun X => D X * f X)) 0 := by
  have hd : Integrable D (product ι r) := by
    by_contra bad
    exact nz (integral_undef bad)
  let F' (z : ℝ) (X : ι → T) := D X * (Complex.exp (z*f X) * f X)
  have p (z : ℝ) (X : ι → T) :
      HasDerivAt (fun z : ℝ => twist D f z X) (F' z X) z := by
    simpa [twist,F'] using
      ((((hasDerivAt_id' z).ofReal_comp.mul_const (f X)).cexp).const_mul (D X))
  have b (X : ι → T) (z : ℝ) (hz : z ∈ Metric.closedBall 0 1) :
      ‖F' z X‖ ≤ ‖D X‖ * (Real.exp 2 * 2) := by
    simp only [F',norm_mul]
    refine mul_le_mul_of_nonneg_left (mul_le_mul ?_ (bd _) (norm_nonneg _) (by positivity))
      (norm_nonneg _)
    rw [Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by simpa using hz)).trans (bd X)
  have m (z : ℝ) : AEStronglyMeasurable (twist D f z) (product ι r) :=
    hd.aestronglyMeasurable.mul (Continuous.aestronglyMeasurable (f:=fun X => Complex.exp (z*f X)) (by fun_prop))
  have d := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun (z:ℝ) => twist D f z) (F':=F') (Metric.closedBall_mem_nhds (0:ℝ) zero_lt_one)
    (Eventually.of_forall m)
    (by simpa [zeroTwist] using hd) (by simpa [F'] using! hd.aestronglyMeasurable.mul hc.aestronglyMeasurable) (Eventually.of_forall b)
    (hd.norm.mul_const (Real.exp 2 * 2)) (Eventually.of_forall (fun X z _ => p z X))
  simpa [F'] using! d.2

theorem log_derivative :
    HasDerivAt (logTilt r D f) (response r D f) 0 := by
  have d := (differentiate nz hc bd).div_const (partition r D)
  have one : transfer r D f 0 / partition r D = 1 := by rw [at_zero,div_self nz]
  have u := d.clog_real (by rw [one]; exact Complex.one_mem_slitPlane)
  rw [one,div_one] at u
  have e : partition r (fun X => D X * f X) / partition r D = response r D f := by
    rw [response,partition,← integral_div]
    apply integral_congr_ae
    filter_upwards with X
    rw [TiltProduct.law,div_mul_eq_mul_div]
    rfl
  rw [e] at u
  exact u

#print axioms at_zero
#print axioms differentiate
#print axioms log_derivative
end YMCS.Torus.WilsonLoop.Marked.Ball

