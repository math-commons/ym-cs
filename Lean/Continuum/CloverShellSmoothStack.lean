import CloverShellSmoothRate
/-! Every stack of controlled transfer operators obeys the sum of their logarithmic estimates. -/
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
variable {w l h : ℕ} {ρ X Y : ℝ}
open Matrix YMCS.StripPrice YMCS.StripPrice.Cut
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder
variable {I : Type} [Fintype I] [DecidableEq I] {T A : Mat I}
open Torus.Bridge

theorem charged_stack (p : 0 ≤ β) (l a b : ℕ) (t : 0 < i)
    {x : Stack r} (c : RowAt (Charged β l a b i B r) x n u) :
    Charged β l a b i B x.steps x.probeAt n u := by
  induction c with
  | mark h p v => exact v
  | blank d =>
    refine Eventually.of_forall fun j H V q => ?_
    simpa [Stack.steps,Stack.probeAt] using charged_empty p l a b t q d
  | @glue x y n m u v _ _ c d =>
    unfold Charged at c d ⊢
    filter_upwards [c,d] with j f g H V q
    haveI : Nonempty H.J := heat_nonempty H (by
      have z := q.2.1 1 one_pos
      rw [pow_one] at z
      rw [z,Complex.ofReal_re]
      exact signed_pos p _ _ _)
    rw [Stack.steps,Stack.probeAt,q.1.pair x.inside y.inside]
    refine (norm_mul_le _ _).trans ((mul_le_mul (g H V q) (f H V q) (norm_nonneg _)
      ((norm_nonneg _).trans (g H V q))).trans_eq ?_)
    rw [Nat.cast_add,show ((n:ℝ)+m)*B-(u+v)/32 = (n*B-u/32)+(m*B-v/32) by ring,
      Real.exp_add,show x.steps + 1 + y.steps + 1 = (x.steps+1)+(y.steps+1) by omega,pow_add]
    ring
end Unpaired

end YMCS.Marked.Shell
end
