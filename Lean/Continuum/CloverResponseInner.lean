import CloverResponseTwoBound
/-! The pure inner product is Hermitian and its diagonal is the squared response norm. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Replicas
open Torus Torus.Rigid Cyclic
open Stencil
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}

def pairing (β : ℝ) (f h : Field N → ℂ) :=
  expectation β 0 (fun U => f U * conj (h U))

lemma pairing_star (β : ℝ) (f h : Field N → ℂ) :
    conj (pairing β f h) = pairing β h f := by
  unfold pairing
  have e := Reversal.conjugate_expectation β 0 (fun U => f U * conj (h U))
  simpa only [neg_zero,Complex.star_def,map_mul,starRingEnd_self_apply,mul_comm] using e

lemma pairing_power (p : 0 ≤ β) (f : Field N → ℂ) :
    pairing β f f = (power β f:ℂ) := by
  have e : (∫ U, density β 0 U * (f U * conj (f U)) ∂prior N) = (square β f:ℂ) := by
    simp only [square,zero_density,Complex.mul_conj,Complex.normSq_eq_norm_sq,
      ← Complex.ofReal_mul,integral_complex_ofReal]
  have z := strict_trace N p 0
  have t : ‖Z N β 0‖ = (Z N β 0).re := by
    conv_lhs => rw [z.1,Complex.norm_real,Real.norm_of_nonneg z.2.le]
  rw [pairing,expectation,e,power,t,Complex.ofReal_div]
  conv_lhs => rw [z.1]

lemma pairing_left (β : ℝ) (b : Continuous f) (c : Continuous h) (a : Continuous D) :
    pairing β (fun U => f U - h U) D = pairing β f D - pairing β h D := by
  simp only [pairing,sub_mul]
  exact avg_sub (f:=fun U => f U * conj (D U)) (h:=fun U => h U * conj (D U))
    (b.mul a.star) (c.mul a.star) _ _

lemma pairing_right (β : ℝ) (b : Continuous f) (c : Continuous h) (a : Continuous D) :
    pairing β D (fun U => f U - h U) = pairing β D f - pairing β D h := by
  rw [← pairing_star, pairing_left β b c a,map_sub,pairing_star,pairing_star]

end YMCS.Marked.Replicas
end
