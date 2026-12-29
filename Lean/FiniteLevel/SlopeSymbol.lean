import SlopeJacobian
/-!
# A uniform free gap and the exact two-spin response to a transverse link insertion
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


open Real
def even (q : Triple) := 2 - cos (q 0) - cos (q 1) - cos (q 2)
def sine (q : Triple) : Triple := fun i => sin (q i)
def cosine (q : Triple) : Triple := fun i => cos (q i)
def symbol (q : Triple) := rep (even q) (sine q)
def prop (q : Triple) := invSpin (even q) (sine q)
def vertex (q : Triple) (i : Fin 3) := velocity (sine q) (cosine q) i

theorem gap (q : Triple) : 1 ≤ mag (even q) (sine q) := by
  have b (i) : 0 ≤ 1 - cos (q i) := sub_nonneg.mpr (Real.cos_le_one _)
  have h : mag (even q) (sine q) =
      1 + 2*((1-cos (q 0))*(1-cos (q 1)) + (1-cos (q 0))*(1-cos (q 2))
        + (1-cos (q 1))*(1-cos (q 2))) := by
    unfold mag even sine
    linarith only [Real.sin_sq_add_cos_sq (q 0),Real.sin_sq_add_cos_sq (q 1),
      Real.sin_sq_add_cos_sq (q 2)]
  rw [h]
  have := b 0
  have := b 1
  have := b 2
  exact le_add_of_nonneg_right (by positivity)

theorem inverse_symbol (q : Triple) :
    prop q * symbol q = 1 ∧ symbol q * prop q = 1 :=
  inverse (zero_lt_one.trans_le (gap q))

theorem link (q : Triple) (i : Fin 3) :
    vertex q i = (sin (q i):ℂ) • (1 : Spinor) +
      (Complex.I*(cos (q i):ℂ)) • gamma i := by
  rw [vertex,velocity,gamma_rep]
  fin_cases i <;> simp [Fin.sum_univ_three,axisPart,cosine,sine]

theorem determinant (q : Triple) : (symbol q).det = (mag (even q) (sine q):ℂ) := by
  rw [symbol,rep,Matrix.det_fin_two_of]
  apply Complex.ext <;> simp [mag,sq,Complex.mul_re,Complex.mul_im] <;> ring

#print axioms gap
#print axioms inverse_symbol
#print axioms link
#print axioms determinant

end YMCS.Terminal.Band
