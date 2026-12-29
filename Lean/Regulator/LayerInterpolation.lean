import LayerRecovery
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

variable (p : Cut P) (s : star S*S = 1)
variable (e : Cycle P S m)

def interp (P S A : Kernel N) (u : ℝ) :=
  1-S+P*A + u • ((1-P)*A)

lemma alternate (P S A : Kernel N) (u : ℝ) :
    interp P S A u = 1-S + (P + u • (1-P))*A := by
  rw [interp,add_mul,smul_mul_assoc,add_assoc]

include p s e in
lemma open_lower (a : Commute P A)
    (g : ∀ x : Vec N, ‖x‖ ≤ ‖act (1-S^m+A) x‖) (x : Vec N) :
    ‖x‖ ≤ 2*(m:ℝ)*‖act (1-S+P*A) x‖ := by
  have h := (copies p s x m).trans (mul_le_mul_of_nonneg_left
    (retained_bound p s e a g x) (by positivity))
  have t : ‖act (chain P S m) (act P x)‖ ≤ (m:ℝ)*‖act (1-S+P*A) x‖ := by
    apply le_of_pow_le_pow_left₀ (two_ne_zero' ℕ) (by positivity)
    exact h.trans_eq (by ring)
  linarith only [recover_bound p s e A x,t]

lemma move_norm (A B : Kernel N) (x : Vec N) (u : ℝ) (b : 0 ≤ u) :
    ‖act (A+u • B) x‖ ≤ ‖act A x‖ + u*‖act B x‖ := by
  rw [run_add,run_scale]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg b]

include p in
lemma compare (f : ∀ x : Vec N, ‖act A x‖ ≤ ‖act (1-S+A) x‖)
    {u : ℝ} (v : u ∈ Set.Icc (0:ℝ) 1) (x : Vec N) :
    ‖act (1-S+P*A) x‖ ≤ 2*‖act (interp P S A u) x‖ := by
  have t := p.other.contract (act A x)
  rw [← run_mul] at t
  have full := move_norm (interp P S A u) ((1-P)*A) x (1-u) (sub_nonneg.mpr v.2)
  have w : interp P S A u + (1-u) • ((1-P)*A) = 1-S+A := by
    rw [interp,add_assoc,← add_smul,add_sub_cancel,one_smul,add_assoc,
      ← add_mul,add_sub_cancel,one_mul]
  have start := norm_sub_le (act (interp P S A u) x) (act (u • ((1-P)*A)) x)
  rw [← run_sub,show interp P S A u - u • ((1-P)*A) = 1-S+P*A by
    rw [interp,add_sub_cancel_right],run_scale,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg v.1] at start
  rw [w] at full
  linarith only [f x,t,full,start]
end
end YMCS.Torus.WilsonFree.Layers
