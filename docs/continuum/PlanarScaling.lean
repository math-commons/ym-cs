import TileCover
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
/-!
# Low-frequency scaling on a joint limit of the two grid parameters
-/
set_option autoImplicit false
noncomputable section
open Filter Finset Real MeasureTheory
open scoped Topology Classical
namespace YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
variable {D N n i j : ℕ}

def base (x : Plane) := (x 0)^2 + (x 1)^2
def R (x : Plane) := 2*π * √(base x)
def f0 (x : Plane) (a : Pair) := freq (side a) (cell x a).1
def f1 (x : Plane) (a : Pair) := freq (side a) (cell x a).2

lemma R_pos {x : Plane} (hx : x ≠ 0) : 0 < R x := by
  have p : 0 < base x := by
    by_contra! h
    apply hx
    funext i
    unfold base at h
    have a : x 0 = 0 := by nlinarith [sq_nonneg (x 1)]
    have b : x 1 = 0 := by nlinarith [sq_nonneg (x 0)]
    fin_cases i
    · exact a
    · exact b
  unfold R
  positivity

lemma lap_limit {u : Pair → ℝ} {y : ℝ} (h : Tendsto u atTop (𝓝 y)) :
    Tendsto (fun a => (a.2:ℝ)^2 * lap (u a / a.2)) atTop (𝓝 ((2*π*y)^2)) := by
  have p := (h.div_atTop secondR).const_mul π
  rw [mul_zero] at p
  have c := continuous_sinc.continuousAt.tendsto.comp p
  have e := ((h.const_mul (2*π)).mul c).pow 2
  rw [sinc_zero,mul_one] at e
  refine e.congr' ?_
  filter_upwards [second.eventually (eventually_gt_atTop 0)] with a ha
  have n : 0 < (a.2:ℝ) := by exact_mod_cast ha
  simp only [Function.comp_apply,sinc,lap]
  split
  · rename_i z
    have w : u a = 0 := (div_eq_zero_iff.mp ((mul_eq_zero.mp z).resolve_left pi_ne_zero)).resolve_right n.ne'
    simp [w]
  · rename_i z
    have w : u a ≠ 0 := by intro r; simp [r] at z
    field_simp
    ring

lemma freq_eq (D n i : ℕ) :
    freq (D*n) i = lap ((index (D*n) i:ℝ)/D/n) := by
  rw [freq,Nat.cast_mul,div_div]

lemma f0_limit (x : Plane) : Tendsto (fun a => (a.2:ℝ)^2*f0 x a) atTop (𝓝 ((2*π*x 0)^2)) := by
  simpa only [f0,side,freq_eq,corner,Matrix.cons_val_zero] using! lap_limit (shrink x 0)

lemma f1_limit (x : Plane) : Tendsto (fun a => (a.2:ℝ)^2*f1 x a) atTop (𝓝 ((2*π*x 1)^2)) := by
  simpa only [f1,side,freq_eq,corner,Matrix.cons_val_one] using! lap_limit (shrink x 1)

lemma mass_limit (x : Plane) :
    Tendsto (fun a => (a.2:ℝ)^2*(f0 x a + f1 x a)) atTop (𝓝 ((R x)^2)) := by
  have p : 0 ≤ base x := by unfold base; positivity
  rw [R,mul_pow,Real.sq_sqrt p,base,mul_add]
  simpa only [mul_add,mul_pow] using! (f0_limit x).add (f1_limit x)

#print axioms mass_limit

end YMCS.Marked.FiniteLevel.MixedUV.Axial.Planar
end
