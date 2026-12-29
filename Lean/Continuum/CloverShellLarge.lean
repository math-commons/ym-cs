import CloverShellTilt
/-! A replicated exceedance is bounded by the global exponential moment with a volume-proportional gain. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open YMCS.StripPrice YMCS.StripPrice.Cut
open Torus.Vacuum.Forest.Coupling Torus.Vacuum.Comparison
open Torus.Bridge.Chart
variable {i r j : ℕ} {f : Probe}
open Torus.Vacuum Torus.Vacuum.Forest
variable {w : Field N → ℝ} {s T : ℝ} {d : Axis}
variable {C D : ℝ}

lemma board_nn (g : ∀ U, 0 ≤ w U) (f : Probe) : 0 ≤ onBoard w f :=
  integral_nonneg fun U => mul_nonneg (div_nonneg (g U) (integral_nonneg g)) (f.pos _)

theorem board_large (h : 0 < i) {w : Field (board 1 i) → ℝ} (b : Continuous w)
    (g : ∀ U, 0 ≤ w U) (p : 0 ≤ β) (q : tiltedCube β C i w) (s : ℝ) (d : Axis) :
    onBoard w (fill 1 i (flag d s)) ≤
      Real.exp (logRate C β i - 1/2*β*((i:ℝ)^3*s)) := by
  let V := board 1 i
  let f := fill 1 i (flag d s)
  let u := (1:ℝ)/2*β*((i:ℝ)^3*s)
  have a : Integrable (fun U => w U / mass V w * f.f (input U)) (prior V) :=
    (query V f).weight (int_real (b.div_const _))
  rw [sub_eq_neg_add,Real.exp_add]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left q.2 (Real.exp_pos (-u)).le)
  rw [← integral_const_mul]
  refine integral_mono a (q.1.const_mul _) ?_
  intro U
  change w U / mass V w * f.f (input U) ≤ Real.exp (-u) *
    (w U / mass V w * Real.exp (energyWeight (1/2) β U))
  rw [mul_left_comm (Real.exp (-u))]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (g U) (integral_nonneg g))
  by_cases e : f.f (input U) = 0
  · rw [e]
    positivity
  refine (f.hi _).trans ?_
  rw [← Real.exp_add,Real.one_le_exp_iff]
  rw [add_comm,← sub_eq_add_neg]
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (board_energy h U e) (by positivity))

theorem root_gain (h : 0 < i) (l : Real.log β ≤ (i:ℝ)^3) (s : ℝ)
    {x : ℝ} (u : x ^ ((2*i)^3) ≤
      Real.exp (logRate C β i - 1/2*β*((i:ℝ)^3*s))) :
    x ≤ Real.exp (C/8+1-β*s/16) := by
  apply le_of_pow_le_pow_left₀ (by positivity : (2*i)^3 ≠ 0) (Real.exp_pos _).le
  rw [← Real.exp_nat_mul]
  refine u.trans (Real.exp_le_exp.mpr ?_)
  unfold logRate
  push_cast
  linarith only [l,show 0 ≤ (i:ℝ)^3 by positivity]

end YMCS.Marked.Shell
end
