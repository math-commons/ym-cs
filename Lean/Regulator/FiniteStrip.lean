import ShiftDecay
import Aliases

/-! Exponential decay on any finite Fourier mesh, with a common constant
for observations at distinct offsets. A single coordinate is complexified. -/

namespace YMCS.FiniteStrip
open Finset Complex
noncomputable section

variable {ι : Type*} [Fintype ι] {s M h d : ℝ}
    {G : ι → ℂ → ℂ} {w : ι → ℂ}

def row (G : ι → ℂ → ℂ) (w : ι → ℂ) (z : ℂ) :=
  ∑ i, w i * G i z

theorem shift (τ : Equiv.Perm ι) (period : ∀ i z, G i (z+h) = G (τ i) z)
    (phase : ∀ i, w i = exp (I * ↑(h*d)) * w (τ i)) (z : ℂ) :
    row G w (z+h) = exp (I * ↑(h*d)) * row G w z := by
  unfold row
  rw [mul_sum]
  conv_rhs => rw [← Equiv.sum_comp τ]
  refine sum_congr rfl fun i _ => ?_
  rw [period, phase i, mul_assoc]

/-- The weights include the mesh normalization. The functions are
entries of the symbol shifted in a single real coordinate. -/
theorem decay (hs : 0 < s) (hm : 0 ≤ M) (hh : 0 < h)
    (τ : Equiv.Perm ι) (period : ∀ i z, G i (z+h) = G (τ i) z)
    (phase : ∀ i, w i = exp (I * ↑(h*d)) * w (τ i)) (cycle : |h*d| ≤ Real.pi)
    (norm : (∑ i, ‖w i‖) ≤ 1)
    (hf : ∀ i, ∀ z : ℂ, |z.im| ≤ s → DifferentiableAt ℂ (G i) z)
    (bound : ∀ i, ∀ z : ℂ, |z.im| ≤ s → ‖G i z‖ ≤ M) :
    Real.exp (|d| * s/Real.pi*Real.log 2) * ‖row G w 0‖ ≤ 2*M := by
  apply ShiftDecay.decay hs hm hh _ _ cycle (shift τ period phase)
  · intro z hz
    exact DifferentiableAt.fun_sum fun i _ =>
      (differentiableAt_const _).mul (hf i _ hz)
  · intro z hz
    unfold row
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ i, ‖w i‖ * M := by
        refine sum_le_sum fun i _ => ?_
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left (bound i _ hz) (norm_nonneg _)
      _ ≤ M := by rw [← sum_mul]; exact mul_le_of_le_one_left hm norm

open Aliases

theorem cost {r : ℝ} (hr : 0 < r) (i : ℤ) :
    1 ≤ (1 + 1/r)^2 * Aliases.w i * Real.exp (2*r*i.natAbs) := by
  let x := (i.natAbs : ℝ)
  have hx : 0 ≤ x := Nat.cast_nonneg _
  have h0 := Real.add_one_le_exp (r*x)
  have e : 1+x ≤ (1+1/r)*Real.exp (r*x) := by
    calc
      _ ≤ (1+1/r)*(r*x+1) := by
        field_simp
        nlinarith [mul_nonneg (sq_nonneg r) hx]
      _ ≤ _ := mul_le_mul_of_nonneg_left h0 (by positivity)
  rw [Aliases.w,show 2*r*(i.natAbs:ℝ) = r*x + r*x by dsimp [x];ring,Real.exp_add]
  change 1 ≤ _ * (1 / (1 + x)^2) * _
  field_simp
  have a := pow_le_pow_left₀ (by positivity) e 2
  field_simp at a
  rw [mul_comm x r] at a
  linarith

def dist (m : Index) : ℝ :=
  (m.1.natAbs:ℝ) + m.2.1.natAbs + m.2.2.natAbs

theorem cubeCost {r : ℝ} (hr : 0 < r) (m : Index) :
    1 ≤ (1+1/r)^6 * W m * Real.exp (2*r*dist m) := by
  have h := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (cost hr m.1) (cost hr m.2.1)) (cost hr m.2.2)
  refine h.trans_eq ?_
  rw [dist,mul_add,mul_add,Real.exp_add,Real.exp_add,W]
  ring

/-- The bound is independent of the mesh, aspect ratio and location
of the half-period tie. The exponential input can be obtained by
complexifying just the largest coordinate for each displacement. -/
theorem weighted {r : ℝ} (hr : 0 < r) {S : Finset Index} {a : Index → ℂ} (hm : 0 ≤ M)
    (one : ∀ m ∈ S, Real.exp (3*r*dist m) * ‖a m‖ ≤ 2*M) :
    ∑ m ∈ S, Real.exp (r*dist m)*‖a m‖ ≤ 54 * (1+1/r)^6 * M := by
  calc
    _ ≤ ∑ m ∈ S, ((1+1/r)^6 * (2*M)) * W m := by
      refine sum_le_sum fun m hx => ?_
      have w0 : 0 ≤ W m := by unfold W Aliases.w; positivity
      calc
        _ ≤ ((1+1/r)^6 * W m * Real.exp (2*r*dist m)) *
            (Real.exp (r*dist m)*‖a m‖) :=
          le_mul_of_one_le_left (by positivity) (cubeCost hr m)
        _ = ((1+1/r)^6 * W m) * (Real.exp (3*r*dist m) * ‖a m‖) := by
          rw [show 3*r*dist m = 2*r*dist m + r*dist m by ring,Real.exp_add]
          ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left (one m hx) (by positivity :
            0 ≤ (1+1/r)^6 * W m)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left (cube S)
        (by positivity : 0 ≤ (1+1/r)^6 * (2*M))).trans_eq (by ring)

end
end YMCS.FiniteStrip
