import SlopeShift
/-!
# The transverse derivative of the actual spin bubble with two Pauli color factors
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


lemma mag_d (q : Triple) (k : Fin 3) :
    DifferentiableAt ℝ (fun t => mag (even (step q k t)) (sine (step q k t))) 0 := by
  have e := (even_d q k).differentiableAt
  have d (i) := (sin_d q i k).differentiableAt
  exact (((e.pow 2).add ((d 0).pow 2)).add ((d 1).pow 2)).add ((d 2).pow 2)

lemma prop_d (q : Triple) (k : Fin 3) (i j : Spin) :
    DifferentiableAt ℝ (fun t => prop (step q k t) i j) 0 := by
  have u := (mag_d q k).hasDerivAt.ofReal_comp.differentiableAt
  have x := u.inv (Complex.ofReal_ne_zero.mpr (zero_lt_one.trans_le
    (gap (step q k 0))).ne')
  have e := (even_d q k).ofReal_comp.differentiableAt
  have b (i) := (sin_d q i k).neg.ofReal_comp.differentiableAt
  refine x.mul ?_
  fin_cases i <;> fin_cases j
  · exact e.add ((b 2).const_mul Complex.I)
  · exact (b 0).sub ((b 1).const_mul Complex.I)
  · exact (b 0).neg.sub ((b 1).const_mul Complex.I)
  exact e.sub ((b 2).const_mul Complex.I)

def bubble (q : Triple) (i k j : Fin 3) (t : ℝ) : ℂ :=
  2 * ((prop q * vertex q i) * prop (step q k t) * vertex q j).trace

def coefficient (q : Triple) (i k j : Fin 3) : ℂ :=
  let X := maurer (even q) (sine q) (cosine q)
  (-2:ℂ) * (X i * X k * X j).trace

theorem bubble_d (q : Triple) (i k j : Fin 3) :
    HasDerivAt (bubble q i k j) (coefficient q i k j) 0 := by
  have h := response (L:=prop q * vertex q i) (R:=vertex q j) (g:=fun t => prop (step q k t))
    (symbol_d q k) (fun t => (inverse_symbol _).1) (inverse_symbol _).2 (prop_d q k)
  change HasDerivAt (fun t => bubble q i k j t) _ _
  simpa only [step_zero,prop,vertex,coefficient,maurer,Matrix.mul_assoc,bubble] using h

#print axioms mag_d
#print axioms prop_d
#print axioms bubble_d

end YMCS.Terminal.Band
