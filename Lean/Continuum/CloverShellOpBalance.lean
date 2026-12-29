import CloverShellOpActual
/-! A common empty interval of 2i links makes the two remaining normalization factors exact thermal costs. The total bulk coefficient is zero. -/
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

variable {s : ℕ}

def logStack (β : ℝ) (k : ℤ) (a b s i : ℕ) (x : Stack r) :=
  (x.count:ℝ) * penalty β k s (span r i) a b +
    ((x.gaps+2*i:ℕ):ℝ) * penalty β k s (2*i) a b

lemma stack_volume (x : Stack r) (e : s = x.steps+1+2*i) :
    x.count * span r i + (x.gaps+2*i) * (2*i) = 2*i*s := by
  rw [e,x.length_total,span]
  ring

lemma stack_bulk (x : Stack r) (e : s = x.steps+1+2*i) (y : ℝ) :
    (x.count:ℝ) * ((span r i:ℝ) / s * y) +
      ((x.gaps+2*i:ℕ):ℝ) * (((2*i:ℕ):ℝ) / s * y) = ((2*i:ℕ):ℝ) * y := by
  have m := congrArg (fun n : ℕ => (n:ℝ)) (stack_volume x e)
  have v : 0 < (s:ℝ) := by exact_mod_cast (show 0 < s by omega)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_mul (2*i)] at m
  field_simp
  linear_combination y * m

lemma heat_positive (p : 0 ≤ β) (k : ℤ) (s a b : ℕ) : 0 < heatZ β k s a b :=
  (strict_trace _ p _).2

theorem stack_cancellation (p : 0 ≤ β) (k : ℤ) (a b : ℕ)
    (x : Stack r) (e : s = x.steps+1+2*i) :
    Real.exp (logStack β k a b s i x) =
      heatZ β k (span r i) a b ^ x.count * heatZ β k (2*i) a b ^ (x.gaps+2*i) /
        heatZ β k s a b ^ (2*i) := by
  have t (d : ℕ) : penalty β k s d a b =
      Real.log (heatZ β k d a b) - d / (s:ℝ) * Real.log (heatZ β k s a b) := rfl
  rw [logStack,t,t,mul_sub,mul_sub,sub_add_sub_comm,stack_bulk x e,
    Real.exp_sub,Real.exp_add,Real.exp_nat_mul,Real.exp_nat_mul,Real.exp_nat_mul,
    Real.exp_log (heat_positive p _ _ _ _),Real.exp_log (heat_positive p _ _ _ _),
    Real.exp_log (heat_positive p _ _ _ _)]

end Unpaired

end YMCS.Marked.Shell
end
