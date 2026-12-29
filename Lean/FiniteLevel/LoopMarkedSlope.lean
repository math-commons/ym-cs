import LoopMarkedTiltJet

/-!
# From linear-in-scalar logarithmic errors to signed mean errors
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

include nz hc bd

theorem from_log {u : ℂ} {q B : ℝ}
    (h : ∀ z : ℝ, |z| * q ≤ 1 → ‖logTilt r D f z - z*u‖ ≤ |z| * B) :
    ‖response r D f - u‖ ≤ B := by
  have y := (log_derivative nz hc bd).tendsto_slope_zero
  have zero : logTilt r D f 0 = 0 := by rw [logTilt,at_zero,div_self nz,Complex.log_one]
  have e := (y.sub_const u).norm
  refine le_of_tendsto e ?_
  have p : ∀ᶠ z : ℝ in 𝓝 0, |z| * q ≤ 1 :=
    ((continuous_id.abs.mul continuous_const).tendsto 0).eventually
      (ge_mem_nhds (by simp))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds p] with z hz hq
  have n : z ≠ 0 := hz
  have c : (z:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr n
  simp only [zero_add,zero,sub_zero,Complex.real_smul,Complex.ofReal_inv]
  rw [show (z:ℂ)⁻¹ * logTilt r D f z - u = (logTilt r D f z - z*u) / z by field_simp]
  rw [norm_div,Complex.norm_real,Real.norm_eq_abs,div_le_iff₀ (abs_pos.mpr n),mul_comm B]
  exact h z hq

#print axioms from_log
end YMCS.Torus.WilsonLoop.Marked.Ball

