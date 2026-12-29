import LongWhitening
import DerivativeRows

open Matrix Filter Topology Finset
open scoped ContDiff ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Slice
open Cells Schur.Estimate LatticePaths Prediction Germ Stationary
noncomputable section
variable {l : ℕ+} {M : Shape}

open YMCS.Ward.Path YMCS.HighForm.Series

variable {β τ : ℝ} {A : Field (fine l M) → ℝ} {C : Schur.Cov (fine l M)}
    (B : Branch l M β τ A) (old : Solved τ (fine l M) β C A) (ht : 0 < τ)

variable (W : Form (bare l M τ (normalizedAction β A) 1 1))

variable {m K a α D : ℝ} (d : Decay m K a) (p : 0 < α)
    (b : Moment (anchor l M) (HighForm.root W.symm) α D) (u : LocalForce B W m K)
open Real


def longResponse (τ D K α : ℝ) :=
  D ^ 2 * (exp (α * 13) * Real.sqrt (K * (4 / τ)))

include d u ht p b in
theorem long_column (x : Site M) (v : Space M)
    (f : focused v x) (unit : angular (vel v) ≤ 1) (i : Free l M) :
    exp (α * dist (anchor l M i) (corner l M x)) * ‖response B v i‖ ≤
      longResponse τ D K α := by
  have k := d.k
  have hp := p
  have bound := u.force_size v
  have t : ‖W.op (response B v)‖ ≤ Real.sqrt (K * (4/τ)) := by
    apply Real.le_sqrt_of_sq_le
    exact bound.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right
      (by linarith : 4 * angular (vel v) ≤ 4) ht.le) k.le)
  suffices hh : ∀ j, exp (α * dist (anchor l M j) (corner l M x)) *
      ‖W.op (response B v) j‖ ≤ exp (α * 13) * Real.sqrt (K * (4 / τ)) by
    have z := moment_weighted b p _ _ (moment_weighted b p _ _ hh) i
    rwa [invert_high W.symm W.positive,← mul_assoc,← pow_two] at z
  intro j
  rcases le_or_gt (dist (anchor l M j) (corner l M x)) 13 with h|h
  · exact mul_le_mul (exp_le_exp.mpr (mul_le_mul_of_nonneg_left h hp.le))
      ((PiLp.norm_apply_le _ j).trans t) (norm_nonneg _) (exp_pos _).le
  · rw [u.support x v f j h,norm_zero,mul_zero]
    positivity

def longPrice (l : ℕ+) (τ D K α : ℝ) :=
  cornerCount l (α/2) * (3 * (3 * longResponse τ D K α))

include d u ht b p in
theorem long_rows (j : Free l M) :
    derivativeRow (response B) (α/2) j ≤ longPrice l τ D K α := by
  have hp := half_pos p
  have q : 0 ≤ longResponse τ D K α := by unfold longResponse; positivity
  rw [longPrice]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (corner_count hp j) (by positivity))
  rw [sum_mul,derivativeRow]
  apply sum_le_sum
  intro x _
  let y := dist (anchor l M j) (corner l M x)
  have h (i c : Axis) : exp (α/2 * y) * ‖response B (probe x i c) j‖ ≤
      exp (-(α/2) * y) * longResponse τ D K α := by
    rw [show α/2 * y = -(α/2)*y + α*y by ring,Real.exp_add,mul_assoc]
    exact mul_le_mul_of_nonneg_left (long_column B ht W d p b u x _ (probe_focus x i c)
      (unit_probe x i c).le j) (exp_pos _).le
  have e := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun c _ => h i c))
  refine e.trans_eq ?_
  simp [Axis]
  unfold y
  ring


/-- Even after previous eliminations, one uniform exponential moment of
the actual vacuum Hessian suffices. The implication, including both rates
and both prices, is uniform in shape and incoming history. -/
theorem inherited_rows (l : ℕ+) {τ γ D : ℝ} (ht : 0 < τ) (g : 0 < γ) (n : 0 ≤ D) :
    ∃ α J R, 0 < α ∧
    ∀ {M : Shape} {β : ℝ} {C : Schur.Cov (fine l M)} {A : Field (fine l M) → ℝ},
      Solved τ (fine l M) β C A → ∀ (B : Branch l M β τ A),
      ∃ W : Form (bare l M τ (normalizedAction β A) 1 1),
        Moment (anchor l M) W.op γ D →
          Moment (anchor l M) (HighForm.root W.symm) α J ∧
          ∀ j, derivativeRow (response B) (α/2) j ≤ R := by
  obtain ⟨m,K,a,d,h⟩ := uniform_force l ht
  have k := add_pos d.k d.p
  obtain ⟨L,r,t,e⟩ := choose_split d.p k g (1+(K+m)⁻¹*D)
  refine ⟨r,longCost l m K r t,longPrice l τ (longCost l m K r t) K r,e.pos,?_⟩
  intro N β C A old B
  obtain ⟨W,u⟩ := h old B
  refine ⟨W,fun b => ?_⟩
  have z := long_whitening d u.control g n e b
  exact ⟨z,long_rows B ht W d e.pos z u⟩

end
end YMCS.Torus.Vacuum.Slice
