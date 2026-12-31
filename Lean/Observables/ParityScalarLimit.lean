import ParityScalarFormula
/-!
# Choose the second lookback before the separation at fixed relative scale
-/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Torus.ParityClover.Grid
open Vacuum Vacuum.Slice Vacuum.Slice.Continuation Cells Vacuum.Comparison
open YMCS.Marked YMCS.Marked.XJ.Match YMCS.Marked.XJ.Match.Compatible
open Vacuum.Slice.Continuation.Combined.Axial
open Vacuum.Slice.Continuation.Combined.Axial.RegularCover
open Compatible.Carry
variable {l : ℕ+} {τ : ℝ} {g L : ℝ}

open YMCS.Curvature.Block.Matching Cluster
variable {S : LadderScheme l τ 1} {r : Rule S.setup} {hL : 0 < L}
    {P : Controls} {v : ℕ+} {u w b : ℕ}
namespace Aligned
variable (A : Aligned S r hL g v P u w) (t : A.Path)
open Flow Retained Passage Scalar
open YMCS.Curvature.Block YMCS.Degrees
open Vacuum.Slice.ScoreRows.Propagation.Assembly.Smoothing.MatrixData
open YMCS.Curvature YMCS.Curvature.Scales
variable (γ D K : ℝ) (p n : ℕ)

theorem majorant_zero (r : Rule S.setup) (B x : ℝ) :
    Tendsto (fun n => majorant r B γ D K p n x 0) atTop (𝓝 0) := by
  have a : (1:ℝ) < l.val := by exact_mod_cast (show 1 < l.val from r.block)
  have t : Tendsto (fun n : ℕ =>
      (r.oddD + r.oddH) * ((l.val:ℝ)*x)^3 / (l.val:ℝ)^n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop_atTop_of_one_lt a)
  simpa only [majorant,zero_mul,mul_zero,zero_div,zero_add,add_zero] using
    (t.const_mul ((K + markFactor S.setup D K * (r.K * x^3))^2)).const_mul 2

theorem small_step (r : Rule S.setup) (L g : ℝ) (v : ℕ+) {x δ : ℝ}
    (hx : 0 < x) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ᶠ u in atTop,
      let z := running (L:=L) (separationIndex v l u) g
      majorant r (L*g/4) γ D K p n x z ≤ δ ∧
      Release.threshold S.setup (3*(L*g/4)^3) * z ≤ (l.val:ℝ)*x := by
  have z : Tendsto (fun u => running (L:=L) (separationIndex v l u) g) atTop (𝓝 0) := by
    simpa only [zero_mul,running,Function.comp_apply] using
      ((sep_limit L).comp (short_separation r.block v)).mul_const (g/4)
  have u := z.const_mul (Release.threshold S.setup (3*(L*g/4)^3))
  rw [mul_zero] at u
  filter_upwards [(majorant_zero γ D K p r (L*g/4) x).eventually (gt_mem_nhds hδ)] with n hn
  have c : Continuous (majorant r (L*g/4) γ D K p n x) := by
    unfold majorant
    fun_prop
  exact ((c.continuousAt.tendsto.comp z).eventually (ge_mem_nhds hn)).and
    (u.eventually (ge_mem_nhds (by positivity : 0 < (l.val:ℝ)*x)))

#print axioms majorant_zero
#print axioms small_step
end Aligned
end YMCS.Torus.ParityClover.Grid
end
