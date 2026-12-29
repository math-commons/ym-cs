import MeshShift

open Finset
open scoped ComplexConjugate Classical
namespace YMCS.Torus.Schur.Window
open YMCS.Torus.Cells AliasStrip IntervalSymbol Aliases MeshCauchy
noncomputable section
variable {M : Shape} {l : ℕ+} {q : Mode M} {k i : Axis} {m : Index} {z : ℂ}

variable {r : Mode M}

def rowCoef (x : Site M) (f : Mode M → ℂ) :=
  (∑ q, q (-x)* f q) / (Fintype.card (Site M):ℂ)

theorem row_shift (x : Site M) (f : Mode M → ℂ) (p : Mode M) :
    rowCoef x (fun q => f (q+p)) = p x * rowCoef x f := by
  rw [rowCoef,rowCoef,← mul_div_assoc,mul_sum]
  refine congrArg (· / (Fintype.card (Site M):ℂ)) ?_
  refine Fintype.sum_equiv (Equiv.addRight p) _ _ (fun q => ?_)
  change _ = p x * ((q (-x) * p (-x)) * f (q+p))
  have t := p.map_add_eq_mul x (-x)
  rw [add_neg_cancel,p.map_zero_eq_one] at t
  linear_combination q (-x) * f (q+p) * t

theorem row_norm (x : Site M) (f : Mode M → ℂ) {B : ℝ} (b : ∀ q, ‖f q‖ ≤ B) :
    ‖rowCoef x f‖ ≤ B := by
  have m : 0 < (Fintype.card (Site M):ℝ) := by positivity
  rw [rowCoef,norm_div,Complex.norm_natCast,div_le_iff₀ m]
  refine (norm_sum_le_of_le univ (n := fun _ => B) (fun q _ => ?_)).trans_eq ?_
  · rw [norm_mul,q.norm_apply,one_mul]
    exact b q
  rw [sum_const,card_univ,nsmul_eq_mul,mul_comm]
  simp [Mode]

lemma row_diff (x : Site M) (G : Mode M → ℂ → ℂ) (h : ∀ q, DifferentiableAt ℂ (G q) z) :
    DifferentiableAt ℂ (fun v => rowCoef x fun q => G q v) z :=
  (DifferentiableAt.fun_sum (fun q _ => (differentiableAt_const _).mul (h q))).div_const _
end
end YMCS.Torus.Schur.Window
