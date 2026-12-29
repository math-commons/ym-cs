import SignedFiveLength
import CloverShellCoarseReach
/-! Cancellation of the linear counterterm in the second difference of logarithms. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate Classical
namespace YMCS.Marked.Shell.LocalPhase
open Torus Torus.Rigid Cyclic Stencil Replicas
open Torus.Bridge.Chart Torus.Vacuum Torus.Vacuum.Comparison
open Unpaired LinkRP
variable {N : Shape} {β : ℝ} {k : ℤ} {L : Period}
variable {r m : ℕ} {F G : Field N → ℂ}


def bend (k : ℤ) (q : Mesh 1) (d : ℕ) :=
  curvature (beta 1 q.a) k (q.sides 2).val (q.sides 0).val (q.sides 1).val d

lemma stretch_dim (q : Mesh 1) (d : ℕ) :
    dim ((q.sides 2).val+d) (q.sides 0).val (q.sides 1).val = (stretch q d).sides := by
  have v := identity_dim (stretch q d).sides
  simpa only [stretch_len,show (0:Axis) ≠ 2 by decide,show (1:Axis) ≠ 2 by decide,
    if_false,if_true,add_zero] using v

lemma volume_balance (q : Mesh 1) (d : ℕ) :
    volumeRatio q + volumeRatio (stretch q (2*d)) = 2 * volumeRatio (stretch q d) := by
  simp [volumeRatio,lengths,Axis,Fin.prod_univ_three,stretch]
  ring

lemma bend_eq (k : ℤ) (q : Mesh 1) (d : ℕ) :
    bend k q d = |Real.exp (balance q k 1 + balance (stretch q (2*d)) k 1 -
      2 * balance (stretch q d) k 1) - 1| := by
  let z := fun N => (Z N (beta 1 q.a) k).re
  have g (N) : 0 < z N := (strict_trace N (beta_pos q).le k).2
  let T := fun N => Real.log (z N)
  have w : balance q k 1 + balance (stretch q (2*d)) k 1 - 2 * balance (stretch q d) k 1 =
      T q.sides + T (stretch q (2*d)).sides - 2 * T (stretch q d).sides := by
    simp only [balance,mul_one]
    change (T q.sides - volumeRatio q * T (cube q.ref)) +
      (T (stretch q (2*d)).sides - volumeRatio (stretch q (2*d)) * T (cube q.ref)) -
      2*(T (stretch q d).sides - volumeRatio (stretch q d) * T (cube q.ref)) = _
    linear_combination -(T (cube q.ref)) * volume_balance q d
  rw [w,bend,curvature,heatZ,heatZ,heatZ,identity_dim,stretch_dim,stretch_dim]
  unfold T
  rw [Real.exp_sub,Real.exp_add,Real.exp_log (g _),Real.exp_log (g _),
    two_mul (Real.log _),Real.exp_add,Real.exp_log (g _),← sq]

theorem bend_limit (k : ℤ) (h : L ∈ sizes) {D : Mesh 1 → ℕ}
    (u : Tiny (approach thermalNode L) id D) :
    Tendsto (fun o => bend k o (D o)) (approach thermalNode L) (𝓝 0) := by
  have v : Tiny (approach thermalNode L) id (fun q => 2*D q) := by
    unfold Tiny at *
    simpa only [Nat.cast_mul,Nat.cast_ofNat,mul_left_comm (2:ℝ),mul_zero] using u.const_mul 2
  obtain ⟨z,b⟩ := balance_limit k h zero_lt_one
  have t := (b.add (b.comp (stretch_limit tendsto_id v))).sub
    ((b.comp (stretch_limit tendsto_id u)).const_mul 2)
  have p := ((Real.continuous_exp.continuousAt.tendsto.comp t).sub_const 1).abs
  rw [show z+z-2*z=0 by ring,Real.exp_zero,sub_self,abs_zero] at p
  exact p.congr fun o => (bend_eq k o (D o)).symm

end YMCS.Marked.Shell.LocalPhase
end
