import FlatPhase
import SectorMass
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
open Matrix Filter Finset MeasureTheory
open scoped Topology ComplexOrder ComplexConjugate Classical
namespace YMCS.Torus.Vacuum.Forest
open Slice Comparison
noncomputable section
variable {M N : Shape} {l : ℕ+} {Y : Laws M} {W : Laws N}
    {s h β τ t r A B F c S : ℝ} {U V : Field M} {k : ℤ}

def ph (z : ℂ) := z / (‖z‖ : ℂ)

lemma norm_ph {z : ℂ} (e : z ≠ 0) : ‖ph z‖ = 1 := by
  rw [ph,norm_div,Complex.norm_real,Real.norm_of_nonneg (norm_nonneg _),
    div_self (norm_ne_zero_iff.mpr e)]

lemma ph_mul (x y : ℂ) : ph (x*y) = ph x * ph y := by
  rw [ph,norm_mul,Complex.ofReal_mul,ph,ph,div_mul_div_comm]

lemma ph_positive {z : ℂ} (e : 0 < z) : ph z = 1 := by
  obtain ⟨a,b⟩ := Complex.pos_iff.mp e
  have g : z = (z.re:ℂ) := by
    apply Complex.ext
    · rfl
    · exact b.symm
  unfold ph
  rw [g,Complex.norm_real,Real.norm_of_nonneg a.le,div_self (Complex.ofReal_ne_zero.mpr a.ne')]

lemma ph_exp (z : ℂ) : ph (Complex.exp z) = Complex.exp (Complex.I * z.im) := by
  rw [ph,Complex.norm_exp,Complex.ofReal_exp,← Complex.exp_sub]
  congr 1
  apply Complex.ext <;> simp

lemma ph_log (z w : ℂ) :
    ‖ph (Complex.exp z)-ph (Complex.exp w)‖ ≤ |z.im-w.im| := by
  have g := Real.norm_exp_I_mul_ofReal_sub_one_le (x := z.im-w.im)
  have e := norm_ph (Complex.exp_ne_zero w)
  rw [ph_exp] at e
  rw [ph_exp,ph_exp]
  rw [← div_one ‖_ - _‖,← e,← norm_div,sub_div,div_self (Complex.exp_ne_zero _),
    ← Complex.exp_sub,← mul_sub,← Complex.ofReal_sub]
  exact g

def align (Y : Laws M) := conj (ph (Y.a 1))

lemma aligned (a : Y.a 1 ≠ 0) (U : Field M) :
    ‖direction (align Y) Y U - 1‖ = ‖ph (Y.a U)-ph (Y.a 1)‖ := by
  have m := norm_ph a
  have z : align Y * ph (Y.a 1) = 1 := by
    rw [align,mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq,m]
    norm_num
  have q : direction (align Y) Y U = align Y * ph (Y.a U) := by rw [direction,ph,mul_div_assoc]
  rw [q,← z,← mul_sub,norm_mul,align,RCLike.norm_conj,m,one_mul]

end
end YMCS.Torus.Vacuum.Forest
