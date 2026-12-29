import CloverShellSmoothDifference
/-! Use a separate block of w time links for each difference. One further block is retained for summability. -/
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

lemma unit_cost (p : 0 ≤ X) (q : X ≤ 1) (d w : ℕ) :
    (w:ℝ) * (1-X^d) * X^w ≤ d := by
  have a := mul_le_mul_of_nonneg_right (begin_power p q d) (by positivity : 0 ≤ (w:ℝ)*X^w)
  have b := mul_le_mul_of_nonneg_right (end_power p q w) (Nat.cast_nonneg (α:=ℝ) d)
  linarith only [a,b,show 0 ≤ (d:ℝ)*X^w by positivity]

theorem high_decay (p : 0 ≤ X) (q : X ≤ 1) (a : w+w*h ≤ m) (d : ℕ) :
    (w:ℝ)^h * |X^m*(1-X^d)^h| ≤ (d:ℝ)^h * X^w := by
  have e : 0 ≤ 1-X^d := sub_nonneg.mpr (pow_le_one₀ p q)
  rw [abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one p q a) (by positivity : 0 ≤ (1-X^d)^h))
    (by positivity : 0 ≤ (w:ℝ)^h)).trans ?_
  rw [pow_add,pow_mul X]
  exact le_trans (le_of_eq (by
    simp only [mul_pow]
    ring)) (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (by positivity) (unit_cost p q d w) h) (by positivity : 0 ≤ X^w))

end Unpaired

end YMCS.Marked.Shell
end
