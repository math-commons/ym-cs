import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Complex normalization after successive integrations

The index increases towards the ultraviolet, as in Section 2 of
docs/torus-existence.md.  The analytic estimates at one step are
hypotheses. No uniform bounds on the *bare* absolute mass are assumed.
-/

open Finset Filter
open scoped Topology

namespace YMCS.ComplexReturn

variable {B D : ℕ → ℝ} {v C : ℝ}

/-- B is the inverse coupling. v is physical volume times g³. At step j
the site count is v * (B j)^3. The last high integral has output j and
input j+1. The losses from all coarser steps telescope, also with varying
integer dilations. -/
theorem scalar_budget (pos : ∀ j, 0 < B j) (grow : ∀ j, 2 * B j ≤ B (j+1))
    (hv : 0 ≤ v) (hc : 0 ≤ C)
    (step : ∀ j, |D (j+1) - D j| ≤ C * (v * B j ^ 3) / B j ^ 2)
    {i n : ℕ} (hin : i ≤ n) :
    |D n - D i| ≤ C * v * (B n - B i) := by
  rw [← sum_Ico_sub D hin, ← sum_Ico_sub B hin, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro j _
  refine (step j).trans ?_
  calc
    _ = C * v * B j := by
      have := (pos j).ne'
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith [grow j]) (mul_nonneg hc hv)

/-- Including the local tilt L, the total price at the potential failure
grid n is bounded by (C*v+L)*B n. -/
theorem exponent_budget (pos : ∀ j, 0 < B j) (grow : ∀ j, 2 * B j ≤ B (j+1))
    (hv : 0 ≤ v) (hc : 0 ≤ C)
    (step : ∀ j, |D (j+1) - D j| ≤ C * (v * B j ^ 3) / B j ^ 2)
    {L d η : ℝ} (margin : C*v + L + η ≤ d) (n : ℕ) :
    D n - D 0 + L * B n - d * B n ≤ -(η * B n) := by
  have h := (le_abs_self _).trans (scalar_budget pos grow hv hc step (Nat.zero_le n))
  linarith [mul_le_mul_of_nonneg_right margin (pos n).le,
    mul_nonneg (mul_nonneg hc hv) (pos 0).le]

/-- A summable majorant on any number of grids. -/
theorem exp_tail {η : ℝ} (hη : 0 < η) (grow : ∀ j, 2 * B j ≤ B (j+1))
    (large : ∀ j, Real.log 2 ≤ η * B j)
    {i n : ℕ} (hin : i ≤ n) :
    ∑ j ∈ Ico i n, Real.exp (-(η * B j)) ≤ 2 * Real.exp (-(η * B i)) := by
  let E := fun j => Real.exp (-(η * B j))
  have decay (j : ℕ) : 2 * E (j+1) ≤ E j := by
    dsimp [E]
    calc
      _ = Real.exp (Real.log 2 + -(η * B (j+1))) := by
        rw [Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      _ ≤ _ := Real.exp_le_exp.mpr (by
        have h := mul_le_mul_of_nonneg_left (grow j) hη.le
        linarith [large j])
  calc
    _ ≤ ∑ j ∈ Ico i n, 2 * ((-E (j+1)) - (-E j)) := by
      apply sum_le_sum
      intro j _
      change E j ≤ _
      linarith [decay j]
    _ = 2 * (-E n - -E i) := by
      rw [← mul_sum, sum_Ico_sub (fun j => -E j) hin]
    _ ≤ _ := by
      change _ ≤ 2 * E i
      have h : 0 < E n := Real.exp_pos _
      linarith

/-- A signed discrepancy in any normed additive group, e.g. complex
measures with the total variation norm after the unrestricted kernels.
The constant is independent of the number of integrations. -/
theorem return_bound {E : Type*} [SeminormedAddCommGroup E] {err : ℕ → E}
    (pos : ∀ j, 0 < B j) (grow : ∀ j, 2 * B j ≤ B (j+1))
    (hv : 0 ≤ v) (hc : 0 ≤ C)
    (step : ∀ j, |D (j+1) - D j| ≤ C * (v * B j ^ 3) / B j ^ 2)
    {L d η M : ℝ} (hη : 0 < η) (margin : C*v + L + η ≤ d)
    (large : ∀ j, Real.log 2 ≤ η * B j) (hM : 0 ≤ M)
    {i n : ℕ} (hin : i ≤ n)
    (loss : ∀ j ∈ Ico i n, ‖err j‖ ≤ M * Real.exp (D j - D 0 + L * B j - d * B j)) :
    ‖∑ j ∈ Ico i n, err j‖ ≤ M * (2 * Real.exp (-(η * B i))) := by
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (exp_tail hη grow large hin) hM)
  rw [mul_sum]
  refine sum_le_sum fun j hj => (loss j hj).trans ?_
  exact mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (exponent_budget pos grow hv hc step margin j)) hM

section Normalization
variable {K E : Type*} [NormedField K] [SeminormedAddCommGroup E] [NormedSpace K E]
  {z w : K} {δ T A : ℝ}

/-- A relative error for the signed integral and a bound for its modulus
mass give a lower bound after removing the scalar. w is the removed
scalar divided by the original trace. No separate bound on w is needed. -/
theorem reduced_lower (ht : 0 ≤ T) (approx : ‖1 - w*z‖ ≤ δ) (mass : ‖w‖ * T ≤ A) :
    (1-δ)*T ≤ A * ‖z‖ := by
  have hh := norm_sub_norm_le (1 : K) (w*z)
  rw [norm_one, norm_mul] at hh
  have hp : 1-δ ≤ ‖w‖*‖z‖ := by linarith
  calc
    _ ≤ ‖w‖*‖z‖*T := mul_le_mul_of_nonneg_right hp ht
    _ = (‖w‖*T)*‖z‖ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right mass (norm_nonneg _)

/-- Nonvanishing persists in a limit even if the discarded scalar varies
without bound. Only one fixed grid, with A allowed to depend on it. -/
theorem reduced_nonzero {α : Type*} {l : Filter α} [l.NeBot]
    {Z W : α → K} (lim : Tendsto Z l (𝓝 z))
    (ht : 0 < T) (hd : δ < 1)
    (bound : ∀ᶠ i in l, ‖1-W i * Z i‖ ≤ δ ∧ ‖W i‖ * T ≤ A) : z ≠ 0 := by
  have hp : (1-δ)*T ≤ A*‖z‖ := by
    apply ge_of_tendsto (lim.norm.const_mul A)
    filter_upwards [bound] with i hi
    exact reduced_lower ht.le hi.1 hi.2
  rintro rfl
  simpa using (lt_of_lt_of_le (mul_pos (sub_pos.mpr hd) ht) hp)

/-- Cost of dividing a signed measure by its own nearly unit mass. -/
theorem normalize {x y : E} (mass : ‖1-z‖ ≤ δ) (small : δ ≤ 1/2)
    (defect : ‖x-y‖ ≤ δ) (size : ‖y‖ ≤ A) :
    z ≠ 0 ∧ ‖x - z⁻¹ • y‖ ≤ δ * (1+2*A) := by
  have low : (1:ℝ)/2 ≤ ‖z‖ := by
    have := norm_sub_norm_le (1:K) z
    rw [norm_one] at this
    linarith
  have hn := norm_pos_iff.mp (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) low)
  have nonneg := (norm_nonneg _).trans mass
  have scalar : ‖1-z⁻¹‖ ≤ 2*δ := by
    rw [show 1-z⁻¹ = (z-1)/z by rw [sub_div, div_self hn, one_div],
      norm_div, norm_sub_rev]
    apply (div_le_iff₀ (norm_pos_iff.mpr hn)).mpr
    nlinarith
  have eq : x - z⁻¹ • y = x-y+(1-z⁻¹) • y := by rw [sub_smul, one_smul]; abel
  refine ⟨hn, ?_⟩
  rw [eq]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul]
  have he := mul_le_mul scalar size (norm_nonneg _) (mul_nonneg (by norm_num) nonneg)
  linarith

end Normalization

/-- The second exponential cost. Under a positive margin η - L the
right-hand side goes to zero as the observation grid is refined. -/
theorem normalized_return {K E : Type*} [NormedField K]
    [SeminormedAddCommGroup E] [NormedSpace K E]
    {x y : E} {z : K} {b M A L η : ℝ} (hM : 0 ≤ M)
    (hb : 0 ≤ b) (hL : 0 ≤ L)
    (mass : ‖1-z‖ ≤ ‖x-y‖)
    (raw : ‖x-y‖ ≤ M * Real.exp (-(η*b)))
    (small : M * Real.exp (-(η*b)) ≤ 1/2) (size : ‖y‖ ≤ A * Real.exp (L*b)) :
    z ≠ 0 ∧ ‖x - z⁻¹ • y‖ ≤ M * (1+2*A) * Real.exp (-((η-L)*b)) := by
  obtain ⟨hn, he⟩ := normalize (mass.trans raw) small raw size
  refine ⟨hn, he.trans ?_⟩
  have h1 := Real.one_le_exp (mul_nonneg hL hb)
  calc
    _ ≤ M * Real.exp (-(η*b)) * ((1+2*A)*Real.exp (L*b)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hM (Real.exp_pos _).le)
      linarith
    _ = M * (1+2*A) * (Real.exp (-(η*b)) * Real.exp (L*b)) := by ring
    _ = _ := by rw [← Real.exp_add]; ring_nf

/-- The bound on normalized return tends to zero, as needed by
the fixed-grid limit. No large-volume assertion is implicit here. -/
theorem normalized_tail {M A L η : ℝ} (margin : L < η)
    (growth : Tendsto B atTop atTop) :
    Tendsto (fun i => M * (1+2*A) * Real.exp (-((η-L)*B i))) atTop (𝓝 0) := by
  have hp := growth.const_mul_atTop (sub_pos.mpr margin)
  have ht := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)
  simpa [Function.comp_def] using ht.const_mul (M*(1+2*A))

end YMCS.ComplexReturn
