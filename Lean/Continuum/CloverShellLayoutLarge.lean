import CloverShellLayoutEnergy
/-! Exponential tilting on the comparison cube for general width. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Bridge.Chart
namespace Unpaired
variable {ι : Type*} {F : Filter ι} {o : ι → Mesh 1}
variable {r i : ℕ} {L : Period} {δ : ℝ}
variable {s m d b j : ℕ} {B C D t u v : ℝ} {f : Probe}
variable {P : Probe → ℕ → ℝ → Prop}
open Torus.Vacuum Torus.Vacuum.Forest Torus.Vacuum.Comparison
open Torus.Vacuum.Forest.WilsonBall
variable {e : Axis}
theorem forced_large (h : 0 < i) {w : Field (board r i) → ℝ} (b : Continuous w)
    (g : ∀ U, 0 ≤ w U) (p : 0 ≤ β) (q : SingleMoment w (mass (board r i) w) (1/2) β (logRate C β j)) {F : Probe} (t : Requires r i v F) :
    onBoard w (fill r i F) ≤
      Real.exp (logRate C β j - 1/2*β*((i:ℝ)^3*v)) := by
  let V := board r i
  let f := fill r i F
  let u := (1:ℝ)/2*β*((i:ℝ)^3*v)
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
  exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left (forced_energy h t U e) (by positivity))
end Unpaired

end YMCS.Marked.Shell
end
