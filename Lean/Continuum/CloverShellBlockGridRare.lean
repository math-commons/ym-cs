import CloverShellBlockGridInitialLimit
/-! Use the project's positive rejection probability directly, retaining the exact reference to signed trace ratio. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

open scoped Classical
open Torus.Vacuum Torus.Vacuum.Comparison Torus.Vacuum.Forest.Repeated
open Torus.Vacuum.Slice.Continuation.Combined.Axial RegularCover
namespace MarkFlow
variable {l : ℕ+} {τ F D γ ε K μ : ℝ} {p : Setup l τ k}
variable {J I : Laws M} {m : ℕ}
open Torus.Cells Torus.Vacuum.Slice.Continuation
variable {W : Laws N} {T : Field N → ℂ}
variable {A : Channel N M} {t : ℝ} {u v : Field N → ℝ}
open Unpaired
variable {q : Mesh 1} {L : Period}

lemma rare_variation {f : Comparison.Test N} (w : W.positive) (g : W.good)
    (a : f.rare W W D) :
    f.variation W ≤ Real.exp (-D) * W.reference := by
  have x := (event_pair f g).bound
  rw [Complex.norm_real,Real.norm_eq_abs,sq_abs] at x
  have v := (event_pair f g).right
  have y := (div_le_iff₀ w.1).mp a.1
  have z := (div_le_iff₀ w.2).mp a.2
  apply le_of_sq_le_sq _ (mul_pos (Real.exp_pos _) (Laws.reference_pos w)).le
  rw [mul_pow,Laws.reference,Real.sq_sqrt (mul_pos w.1 w.2).le,sq (Real.exp (-D)),mul_mul_mul_comm]
  exact x.trans (mul_le_mul y z v (mul_pos (Real.exp_pos _) w.1).le)

abbrev initLaw (q : Mesh 1) (k : ℤ) := Laws.start q.sides (beta 1 q.a) k

def logPrice (q : Mesh 1) (k : ℤ) :=
  Real.log ((initLaw q k).reference / ‖Z q.sides (beta 1 q.a) k‖)

lemma rare_scale {f : Comparison.Test q.sides}
    (a : f.rare (initLaw q k) (initLaw q k) D) (d : ℕ) :
    scalarFailure q k f d ≤ Real.exp (logPrice q k - D) / q.a^d := by
  have b : (initLaw q k).positive := Laws.actual_positive _ _ _
  have z := norm_pos_iff.mpr (grid_nz k q)
  have h := rare_variation b (Laws.initial _ _ _) a
  rw [scalarFailure,logPrice,sub_eq_add_neg,add_comm,Real.exp_add,
    Real.exp_log (div_pos (Laws.reference_pos b) z),← mul_div_assoc,
    div_div, mul_comm ‖Z q.sides (beta 1 q.a) k‖]
  exact div_le_div_of_nonneg_right h (mul_pos (pow_pos q.pos _) z).le
end MarkFlow

end YMCS.Marked.Shell
end
