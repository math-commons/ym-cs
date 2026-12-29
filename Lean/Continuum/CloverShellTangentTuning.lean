import CloverShellTangentExponent
/-! Realize the moment estimate for any actual Wilson expansion with uniform series parameters. -/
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

def Stable (W : Form (Slice.bare l M τ A V U)) (k : ℤ) (B ε c : ℝ) :=
  Close (YMCS.Conditioned.product volume (B^ε))
    (tilt W (√B)⁻¹ (density (l.val*B) k)) (perturbation ε c B)

theorem tuned (s : Scale l m H) (τ : ℝ) (k : ℤ) (a : 0 < ε) (b : ε < 1/6) :
    ∀ᶠ B : ℝ in atTop, ∃ P, Tuning s (dataPrice s τ k (allowed s)) P ∧
      P.t = (√B)⁻¹ ∧ P.δ/P.t = B^ε ∧
      amplitude P = perturbation ε (windowHigh s τ k) B ∧ amplitude P ≤ 1/8 := by
  let c := windowHigh s τ k
  have d : 0 < c := cutoff_pos s _
  filter_upwards [eventually_gt_atTop 1,(width_zero (by linarith : ε < 1/2)).eventually
    (gt_mem_nhds d),(perturbation_zero b c).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/8))]
    with B p u z
  have e : 0 < B := zero_lt_one.trans p
  have t : 0 < (√B)⁻¹ := by positivity
  have y : (√B)⁻¹ ≤ widthAt ε B := le_mul_of_one_le_left t.le
    (Real.one_le_rpow p.le a.le)
  obtain ⟨P,g,i,j,o⟩ := tuning s (C := dataPrice s τ k (allowed s)) t y u.le (y.trans_lt u)
  have f : P.δ/P.t = B^ε := by rw [i,j,width_ratio ε e]
  have v : amplitude P = perturbation ε c B := by rw [amplitude,f,i,o]; rfl
  exact ⟨P,g,i,f,v,v.trans_le z.le⟩

end
end YMCS.Torus.Vacuum.Comparison
