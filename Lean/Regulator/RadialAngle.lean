import GaugeGerm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

open Matrix Filter
open scoped Topology
namespace YMCS.Ward.Link
open Torus Torus.Prediction Torus.Vacuum
noncomputable section



open Real
variable {M : Shape}

def rad (r : ℝ) := if r = 0 then 1 else arctan r / r

lemma rad_bound (r : ℝ) : |rad r - 1| ≤ r^2 := by
  have aux (x : ℝ) (h : 0 < x) : |arctan x / x - 1| ≤ x^2 := by
    obtain ⟨y,hy,e⟩ := exists_hasDerivAt_eq_slope arctan (fun z => 1/(1+z^2)) h
      continuous_arctan.continuousOn (fun z _ => hasDerivAt_arctan z)
    rw [arctan_zero,sub_zero,sub_zero] at e
    rw [← e,show 1/(1+y^2)-1 = -(y^2/(1+y^2)) by field_simp; ring,
      abs_neg,abs_of_nonneg (by positivity)]
    exact (div_le_self (sq_nonneg _) (by nlinarith)).trans
      (by nlinarith [hy.1,hy.2])
  rcases lt_trichotomy r 0 with h|h|h
  · rw [rad,if_neg h.ne]
    simpa using aux (-r) (neg_pos.mpr h)
  · simp [h,rad]
  · rw [rad,if_neg h.ne']; exact aux r h

def shift (s r : ℝ) := (rad (|s| * r)-1)/s

lemma limit_shift {u : ℝ → ℝ} {a : ℝ} (h : Tendsto u Ward.line (𝓝 a)) :
    Tendsto (fun s => shift s (u s)) Ward.line (𝓝 0) := by
  have d : Tendsto (fun s => |s| * (u s)^2) Ward.line (𝓝 0) := by
    simpa using approach.abs.mul (h.pow 2)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) ?_ d
  intro s
  rw [Function.comp_apply,shift,abs_div]
  by_cases hs : s = 0
  · simp [hs]
  rw [div_le_iff₀ (abs_pos.mpr hs)]
  exact (rad_bound _).trans_eq (by ring)

/-- Link-by-link change from imaginary part divided by real part
to the rotation angle, in units of the prescribed Taylor radius. -/
def radius (ρ : ℝ) (v : Letter M → ℝ) (e : Site M × Axis) :=
  ρ * √(∑ i : Axis, v (e,i)^2)

def angles (ρ : ℝ) (v : Letter M → ℝ) (j : Letter M) :=
  rad (radius ρ v j.1) * v j

def delta (ρ s : ℝ) (v : Letter M → ℝ) (j : Letter M) :=
  shift s (radius ρ v j.1) * v j

variable (ρ : ℝ)

lemma simple (s : ℝ) (u : Letter M → ℝ) (j : Site M × Axis) :
    radius ρ (s • u) j = |s| * radius ρ u j := by
  simp only [radius,Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,sqrt_mul (sq_nonneg s),
    sqrt_sq_eq_abs]
  ring

theorem split (s : ℝ) (u : Letter M → ℝ) :
    angles ρ (s • u) = s • (u + s • delta ρ s u) := by
  funext i
  rw [angles,simple]
  simp only [Pi.smul_apply,Pi.add_apply,delta,shift,smul_eq_mul]
  by_cases h : s = 0
  · simp [h]
  field_simp
  ring

theorem vanished {V : ℝ → Letter M → ℝ} {U} (h : Tendsto V Ward.line (𝓝 U)) :
    Tendsto (fun s => delta ρ s (V s)) Ward.line (𝓝 0) := by
  apply tendsto_pi_nhds.mpr
  intro j
  have hc : Continuous (fun v => radius ρ v (M := M) j.1) := by
    unfold radius; fun_prop
  have d := limit_shift ((hc.tendsto _).comp h)
  simpa only [zero_mul] using! d.mul (tendsto_pi_nhds.mp h j)

end
end YMCS.Ward.Link
