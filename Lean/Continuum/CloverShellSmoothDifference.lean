import CloverShellLayoutIncrement
/-! Finite changes in the longitudinal lattice count, at arbitrary step and order. -/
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

def variation (d : ℕ) (F : ℕ → ℂ) : ℕ → ℕ → ℂ
  | 0, s => F s
  | h+1, s => variation d F h s - variation d F h (s+d)

lemma variation_sum {J : Type} [Fintype J] (f : J → ℕ → ℂ) (d h s : ℕ) :
    variation d (fun s => ∑ j, f j s) h s = ∑ j, variation d (f j) h s := by
  induction h generalizing s with
  | zero => simp [variation]
  | succ h ih =>
    simp only [variation,ih,sum_sub_distrib]

lemma variation_mul (f : ℕ → ℂ) (d h s : ℕ) (c : ℂ) :
    variation d (fun s => c * f s) h s = c * variation d f h s := by
  induction h generalizing s with
  | zero => rfl
  | succ h ih => simp only [variation,ih,mul_sub]

lemma variation_geometric (d h s : ℕ) (x : ℝ) :
    variation d (fun m => ((x^m:ℝ):ℂ)) h s = ((x^s*(1-x^d)^h:ℝ):ℂ) := by
  induction h generalizing s with
  | zero => simp [variation]
  | succ h ih =>
    rw [variation,ih,ih,← Complex.ofReal_sub,pow_add,pow_succ]
    congr 1
    ring

end Unpaired

end YMCS.Marked.Shell
end
