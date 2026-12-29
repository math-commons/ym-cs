import CloverShellTangentLink
/-! Remove the series input hypothesis for physical Wilson forms by a single row estimate. -/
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

def sizeAt (D ε B : ℝ) := D * ((√B)⁻¹ * (2*B^ε))

lemma size_zero (b : ε < 1/2) (D : ℝ) :
    Tendsto (sizeAt D ε) atTop (𝓝 0) := by
  have z := (tendsto_rpow_atTop (show 0 < 1/2-ε by linarith)).inv_tendsto_atTop.const_mul (2*D)
  rw [mul_zero] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B h
  rw [sizeAt,Pi.inv_apply,Real.rpow_sub h,inv_div,Real.sqrt_eq_rpow,div_eq_mul_inv]
  ring

theorem link_uniform (s : Scale l m H) (a : 0 < B)
    (Z : Form (Slice.bare l M τ
      (normalizedAction (l.val*B) (fun U => (l.val*B) * Torus.energy U)) V U))
    (d : Controls m H Z) (b : 2*sizeAt (Slice.gain l m H s.α) ε B ≤ 1/2)
    [LinearOrder (Free l M)] (e : Edge l M) :
    Entries (balls l M (B^ε)) (fun x => (moved Z (√B)⁻¹ x e).val - (U e).val)
      (16 * sizeAt (Slice.gain l m H s.α) ε B) := by
  have r := initial_range (show 0 < (l.val:ℝ)*B by positivity) Z
  apply link_price Z (by positivity) _ b
  intro i
  exact (SpatialCost.boundNorm _ _).trans
    (high_fits Z s.decay d r s.disk.data.pos.le (by positivity) s.rate e i)

end
end YMCS.Torus.Vacuum.Comparison
