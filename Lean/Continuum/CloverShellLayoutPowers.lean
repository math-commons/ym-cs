import CloverShellLayoutCriterion
/-! Powers in the normalized heat spectrum have a uniform modulus in the length of the unmarked interval. -/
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

lemma end_power (p : 0 ≤ X) (q : X ≤ 1) (w : ℕ) :
    (w:ℝ)*(1-X)*X^w ≤ 1-X^w := by
  induction w with
  | zero => simp
  | succ w ih =>
    have e : 0 ≤ 1-X := sub_nonneg.mpr q
    have a := mul_le_mul_of_nonneg_right ih p
    have b := mul_le_mul_of_nonneg_left (show X^(w+1) ≤ 1 from pow_le_one₀ p q) e
    rw [pow_succ] at b
    rw [pow_succ,Nat.cast_succ]
    linarith only [a,b]

lemma begin_power (p : 0 ≤ X) (q : X ≤ 1) (d : ℕ) :
    1-X^d ≤ d*(1-X) := by
  induction d with
  | zero => simp
  | succ d ih =>
    have a := mul_le_mul_of_nonneg_left (show X^d ≤ 1 from pow_le_one₀ p q) (sub_nonneg.mpr q)
    rw [pow_succ,Nat.cast_succ]
    linarith only [ih,a]

lemma heat_modulus (p : 0 ≤ X) (q : X ≤ 1) (a : 2*w ≤ m) (d : ℕ) :
    (w:ℝ)*|X^m-X^(m+d)| ≤ d*X^w := by
  have e : 0 ≤ 1-X^d := sub_nonneg.mpr (pow_le_one₀ p q)
  rw [pow_add,← mul_one_sub,abs_of_nonneg (by positivity)]
  calc
    _ ≤ (w:ℝ)*(X^(w+w)*(d*(1-X))) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul
        (pow_le_pow_of_le_one p q (by omega : w+w ≤ m)) (begin_power p q d)
        e (by positivity)) (by positivity)
    _ = ((w:ℝ)*(1-X)*X^w) * (d*X^w) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity)
      ((end_power p q w).trans (sub_le_self _ (by positivity)))

end Unpaired

end YMCS.Marked.Shell
end
