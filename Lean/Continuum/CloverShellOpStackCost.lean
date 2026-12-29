import CloverShellOpBalance
/-! Normalized decoupling of the signed finite lattice law along one direction for an arbitrary number of occupied cells. -/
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

variable {s : ℕ} {B : ℝ} {x : Stack r}

theorem split_stack (p : 0 ≤ β) (k : ℤ) (a b : ℕ) (h : 0 < i)
    (x : Stack r) (e : s = x.steps+1+2*i) :
    readout β k (dim s a b) x.probeAt ^ (2*i) ≤
      x.bill (fun f => readout β k (dim (span r i) a b) (expand r 2 i f)) *
        Real.exp (logStack β k a b s i x) := by
  have t := stack_actual p k a b h x (by omega : 0 < 2*i) e
  rw [mul_pow,mul_assoc _ (heatZ β k (2*i) a b ^ x.gaps),← pow_add,
    mul_assoc] at t
  rw [stack_cancellation p k a b x e,← mul_div_assoc]
  exact (le_div_iff₀ (pow_pos (heat_positive p _ _ _ _) _)).mpr t

def Admits (β : ℝ) (k : ℤ) (a b s r i : ℕ) (B : ℝ) :=
  ∀ x : Stack r, s = x.steps+1+2*i → logStack β k a b s i x ≤ ((2*i:ℕ):ℝ) * B

lemma stack_cost {a b : ℕ} (x : Stack r) (e : s = x.steps+1+2*i) :
    logStack β k a b s i x ≤ (s:ℝ) *
      (|penalty β k s (span r i) a b| + |penalty β k s (2*i) a b|) := by
  have c : x.count ≤ x.count * (r+1) := Nat.le_mul_of_pos_right _ (by omega)
  have v := x.length_total
  have t : (x.count:ℝ) ≤ s := by exact_mod_cast (show x.count ≤ s by omega)
  have u : ((x.gaps+2*i:ℕ):ℝ) ≤ s := by exact_mod_cast (show x.gaps+2*i ≤ s by omega)
  rw [logStack,mul_add]
  exact add_le_add
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right t (abs_nonneg _)))
    ((mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right u (abs_nonneg _)))

end Unpaired

end YMCS.Marked.Shell
end
