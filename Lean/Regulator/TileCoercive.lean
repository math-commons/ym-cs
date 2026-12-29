import TileLift
set_option autoImplicit false
open Finset Real
open scoped Classical
namespace YMCS.Torus.Squares
noncomputable section
open Cells Prediction
variable {M N P : Shape} {b l : ℕ} {I J : Type}

open Vacuum Vacuum.Forest
variable {k : ℕ+} {A H τ ε δ : ℝ}

variable {U : Field M}

theorem LiftChain.control (h : LiftChain k τ U A ε) (hk : 2 ≤ k.val)
    (p : 0 < τ) (d : 2 ≤ H) (s : 2*τ ≤ H^2) (w : 32*ε ≤ 1) :
    Controlled H ε U A := by
  induction h with
  | bare F => exact bare_control d F
  | @step M U F δ ε Q A old cube err r e ih =>
    obtain ⟨q,v⟩ := old.nn p
    have w₀ : 32*ε ≤ 1 := by linarith
    have l := links_nn (mismatch U F)
    have a : k.val*Q ≤ A := by rw [e]; exact le_add_of_nonneg_right (div_nonneg l p.le)
    intro N b B i j
    refine Controlled.lift (ih w₀) err (by linarith) hk v r w₀ cube a q ?_ B i j
    have m : 0 ≤ k.val*Q := by positivity
    have j : links (mismatch U F) ≤ A * τ :=
      (div_le_iff₀ p).mp (by linarith only [e,m])
    linarith only [j,mul_le_mul_of_nonneg_right s (m.trans a)]

def coercivity (H : ℝ) := ((30*H)^2)⁻¹

theorem coercivity_pos (h : 2 ≤ H) : 0 < coercivity H := by
  have a : 0 < H := by linarith
  unfold coercivity
  positivity

/-- Lower estimate (C0) from (C0a) and the one-step stencil
estimate. It has no constant depending on depth or the periods. -/
theorem LiftChain.lower (h : LiftChain k τ U A ε) (hk : 2 ≤ k.val)
    (p : 0 < τ) (d : 2 ≤ H) (s : 2*τ ≤ H^2) (w : 32*ε ≤ 1)
    (hU : flat 1 U) : coercivity H * energy U ≤ A := by
  have y := Controlled.out (h.control hk p d s w) hU (by linarith) w
  have x := pow_le_pow_left₀ (sqrt_nonneg _) y 2
  rw [sq_sqrt (energy_nonneg U),mul_pow,sq_sqrt (h.nn p).1] at x
  have t : 0 < H := by linarith
  exact (inv_mul_le_iff₀ (by positivity : 0 < (30*H)^2)).mpr x

theorem geometric_budget {θ x : ℝ} (m : 0 ≤ θ)
    (d : 32*x ≤ 1-θ) (n : ℕ) : 32 * ∑ i ∈ range n, x*θ^i ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ',show ∑ i ∈ range n, x*θ^(i+1) =
      θ * ∑ i ∈ range n, x*θ^i by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by rw [pow_succ]; ring, pow_zero,mul_one]
    linarith only [d,mul_le_mul_of_nonneg_left ih m]

end
end YMCS.Torus.Squares
