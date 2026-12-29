import FaceEvents
open Matrix Filter Finset MeasureTheory
open scoped Topology Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice
noncomputable section
variable {M : Shape}

open Colour
open scoped ENNReal


open Real Comparison
variable {F : Field M → ℝ} {B r C c d u D t : ℝ}

variable {N : Shape} {W : Laws N} {X Y : Laws M}
variable {f : Test M} {S T A z R : ℝ}

theorem Away.tail (a : Away f S) (p : ∀ U, 0 ≤ F U) (i : Integrable F (prior M))
    (j : 0 < z) (u : 0 ≤ t*B)
    (v : Integrable (fun U => F U/z * exp (energyWeight t B U)) (prior M) ∧
      (∫ U, F U/z * exp (energyWeight t B U) ∂prior M) ≤ exp T) :
    (∫ U, F U*f.w U ∂prior M)/z ≤ exp (T-t*B*S) := by
  have h (U : Field M) : (F U * f.w U)/z * exp (t*B*S) ≤
      F U/z * exp (energyWeight t B U) := by
    have g := div_nonneg (p U) j.le
    rw [mul_div_right_comm]
    rcases (f.lo U).eq_or_lt with k|k
    · rw [← k,mul_zero,zero_mul]; exact mul_nonneg g (exp_pos _).le
    exact mul_le_mul (mul_le_of_le_one_right g (f.hi U))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (a U k) u)) (exp_pos _).le g
  rw [exp_sub,le_div_iff₀ (exp_pos _),← integral_div,← integral_mul_const]
  exact (integral_mono (((f.weight i).div_const _).mul_const _) v.1 h).trans v.2

theorem Tubes.tail (h : Tubes Y B r C c d t) (a : Prices c D) (v : Physical W X Y)
    (reg : W.Regular) (g : W.good) (w : W.positive) (q : 0 ≤ t) (j : Away f S) :
    f.rare W Y (t*B*S-treePrice M B C d D) := by
  have e := v.regular reg
  have y := (v.run.pairs g).1
  have m := v.run.subprobability g
  have u := mul_nonneg q (zero_le_one.trans h.scale)
  rw [Test.rare,neg_sub]
  exact ⟨j.tail (fun U => (y U).left) Y.ie w.1 u
    (h.pure.relative h.width a h.upper h.scale h.size (fun V => (y V).left) Y.ie
      (fun k U => Complex.ofReal_injective (e.e.inv k U)) m.1 w.1),
    j.tail (fun U => (y U).right) Y.ip w.2 u
    (h.pair.relative h.width a h.upper h.scale h.size (fun V => (y V).right) Y.ip
      (fun k U => Complex.ofReal_injective (e.p.inv k U)) m.2 w.2)⟩

end
end YMCS.Torus.Vacuum.Forest
