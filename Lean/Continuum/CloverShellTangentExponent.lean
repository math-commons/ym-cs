import CloverShellTangentActive
/-! The absolute interaction estimate tends to zero with exponent one half minus three times the window power. -/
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

def perturbation (ε c B : ℝ) := (√B)⁻¹ * (B^ε)^3 / c

lemma perturbation_exact (ε c : ℝ) (p : 0 < B) :
    perturbation ε c B = (B^(1/2-3*ε : ℝ))⁻¹ / c := by
  have u : B^(3*ε : ℝ) = (B^ε)^3 := by
    rw [mul_comm,Real.rpow_mul p.le,show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]
  rw [perturbation,Real.rpow_sub p,inv_div,u,Real.sqrt_eq_rpow,div_eq_mul_inv _ (B^(1/2:ℝ)),mul_comm]

lemma perturbation_zero (a : ε < 1/6) (c : ℝ) :
    Tendsto (perturbation ε c) atTop (𝓝 0) := by
  have e : 0 < 1/2 - 3*ε := by linarith
  have z := (tendsto_rpow_atTop e).inv_tendsto_atTop.div_const c
  rw [zero_div] at z
  refine z.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with B b
  exact (perturbation_exact ε c b).symm

end
end YMCS.Torus.Vacuum.Comparison
