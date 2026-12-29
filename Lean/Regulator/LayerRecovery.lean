import LayerCopies
open Matrix Filter Finset
open scoped Topology ComplexConjugate Matrix.Norms.L2Operator Classical
namespace YMCS.Torus.WilsonFree.Layers
noncomputable section
variable {N : Shape}
variable {S H L E A B C : Kernel N}

variable {P : Kernel N} {m : ℕ}

structure Cycle (P S : Kernel N) (m : ℕ) : Prop where
  pos : 0 < m
  seam : P*S^m = S^m*P
  separate : ∀ r < m, r ≠ 0 → P*S^r*P = 0
  stop : ((1-P)*S)^m = 0

lemma Cycle.open_det (e : Cycle P S m) (p : Cut P) (a : Commute P A) :
    (1-S+P*A).det = (1+P*(A-S^m)).det :=
  WilsonPath.open_det e.pos p.idem a.eq e.seam e.separate e.stop

variable (p : Cut P) (s : star S*S = 1) (e : Cycle P S m)

include p s e in
lemma retained_bound (a : Commute P A)
    (g : ∀ x : Vec N, ‖x‖ ≤ ‖act (1-S^m+A) x‖) (x : Vec N) :
    ‖act P x‖^2 ≤ (m:ℝ)*‖act (1-S+P*A) x‖^2 := by
  have t := g (act P x)
  rw [← run_mul,← WilsonPath.retained P S A e.pos p.idem a.eq e.seam e.separate,
    run_mul] at t
  exact (pow_le_pow_left₀ (norm_nonneg _) t 2).trans
    (retained_source p s e.separate (act (1-S+P*A) x))

include p s e in
lemma recover_bound (A : Kernel N) (x : Vec N) :
    ‖x‖ ≤ ‖act (chain P S m) (act P x)‖ + m*‖act (1-S+P*A) x‖ := by
  have u : chain P S m * (P+(1-P)*(1-S+P*A)) = 1 :=
    WilsonPath.recover _ _ _ _ e.stop (sub_add_cancel _ _) p.drop
  have z : x = act (chain P S m) (act P x) +
      act (chain P S m) (act (1-P) (act (1-S+P*A) x)) := by
    rw [← run_mul,← run_mul (1-P),← run_mul,← run_add,← mul_add,u,run_one]
  calc
    _ = ‖act (chain P S m) (act P x) +
        act (chain P S m) (act (1-P) (act (1-S+P*A) x))‖ := congrArg norm z
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add le_rfl
      ((chain_norm p s _ m).trans (mul_le_mul_of_nonneg_left
        (p.other.contract _) (by positivity))))
end
end YMCS.Torus.WilsonFree.Layers
