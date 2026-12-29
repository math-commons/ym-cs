import CloverShellRotorSeparate
/-! Charge a weight change to the physical diameter of one interaction, using the pinned exponential row. -/
set_option autoImplicit false
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Comparison
open Prediction Cells Slice Schur.Estimate LatticePaths
noncomputable section
variable {M : Shape} {l : ℕ+}
open Angular
variable {τ t r : ℝ} {A : Field (fine l M) → ℝ}
    {V : Field M} {U : Field (fine l M)}
    (W : Form (Slice.bare l M τ A V U))
    {D : Window l M} {F G : Field (fine l M) → ℂ}
    {β ε : ℝ}

open YMCS.Marked.Patch YMCS.Vertices YMCS.OutputRow YMCS.PatchLaw
open Slice.Continuation
variable {m H B : ℝ} {k : ℤ} {s : Scale l m H} {P : Parameters}
    {D₀ : RootIndex l M → HighSeries l M} {C : ℝ}
    {Z₀ : Form (Slice.bare l M τ Torus.energy V U)}

open scoped Matrix.Norms.L2Operator
variable {ρ d : ℝ} {hρ : 0 ≤ ρ} {a : Layer t}
    {B₀ E₀ : Branch l M β τ A} {J : Schur.Cov (fine l M)}

open ScoreRows.Propagation YMCS.Degrees YMCS.ClassicalTail
open YMCS.Marked.Shell.MarkFlow
variable {α : ℝ}

open YMCS.CountableRows YMCS.Ward.Path
variable [LinearOrder (Free l M)] {μ : Measure (Modes l M)}
    {w v : Free l M → ℝ} {K : ℝ}

def Growth (l : ℕ+) (M : Shape) (r : ℝ) (w : Free l M → ℝ) :=
  (∀ i, 0 ≤ w i) ∧ ∀ i j, w j ≤ Real.exp (r * dist (anchor l M j) (anchor l M i)) * w i

omit [LinearOrder (Free l M)] in
lemma grow_support (a : Growth l M (rateOut s) w) (z : Slice.Label l M)
    (i : Free l M) (h : i ∈ supportAt z.val.2) :
    ∀ j ∈ supportAt z.val.2, w j ≤ weightAt s z * w i := by
  intro j k
  apply (a.2 i j).trans
  apply mul_le_mul_of_nonneg_right _ (a.1 i)
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left
    (Metric.dist_le_diam_of_mem (Set.toFinite _).isBounded
      (Set.mem_image_of_mem _ k) (Set.mem_image_of_mem _ h)) (rate_pos s).le)

omit [LinearOrder (Free l M)] in
lemma boost (s : Scale l m H) (P : Parameters)
    (D₀ : RootIndex l M → HighSeries l M) (z : Slice.Label l M) :
    (weightedInput s D₀).charge P z = weightAt s z * (vertices s D₀).charge P z := by
  simp only [Input.charge,weightedInput,vertices,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    Slice.weightAt,abs_of_pos (Real.exp_pos _),mul_assoc]

end
end YMCS.Torus.Vacuum.Comparison
