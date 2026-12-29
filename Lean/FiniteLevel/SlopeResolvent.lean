import SlopeSpin
/-!
# The inverse and left logarithmic derivative of the free two-spin symbol
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Terminal.Band

open Matrix YMCS.Torus
variable {a b c : ℝ} {x y z : Triple}


def mag (a : ℝ) (x : Triple) := a^2 + x 0^2 + x 1^2 + x 2^2

def left (a : ℝ) (x : Triple) (b : ℝ) (y : Triple) : Triple :=
  ![a*y 0 - b*x 0 + x 1*y 2-x 2*y 1,
    a*y 1 - b*x 1 + x 2*y 0-x 0*y 2,
    a*y 2 - b*x 2 + x 0*y 1-x 1*y 0]

def scalarPart (a : ℝ) (x : Triple) (b : ℝ) (y : Triple) :=
  a*b+x 0*y 0+x 1*y 1+x 2*y 2

def invSpin (a : ℝ) (x : Triple) :=
  ((mag a x:ℂ)⁻¹) • rep a (-x)

lemma left_identity (a b : ℝ) (x y : Triple) :
    rep a (-x) * rep b y = rep (scalarPart a x b y) (left a x b y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    apply Complex.ext <;> simp [rep,scalarPart,left,Complex.mul_re,Complex.mul_im] <;>
    ring

lemma conjugate (a : ℝ) (x : Triple) :
    rep a (-x) * rep a x = (mag a x : ℂ) • (1 : Spinor) := by
  rw [left_identity]
  have w : left a x a x = 0 := by ext i; fin_cases i <;> simp [left] <;> ring
  rw [w,gamma_rep]
  simp [mag,scalarPart,sq]

theorem inverse (h : 0 < mag a x) :
    invSpin a x * rep a x = 1 ∧ rep a x * invSpin a x = 1 := by
  have e : invSpin a x * rep a x = 1 := by
    rw [invSpin,smul_mul_assoc,conjugate,smul_smul]
    rw [inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h.ne'),one_smul]
  exact ⟨e,mul_eq_one_comm.mp e⟩

theorem form (a b : ℝ) (x y : Triple) :
    invSpin a x * rep b y = ((mag a x)⁻¹:ℂ) • rep (scalarPart a x b y) (left a x b y) := by
  rw [invSpin,smul_mul_assoc,left_identity]

#print axioms left_identity
#print axioms conjugate
#print axioms inverse
#print axioms form

end YMCS.Terminal.Band
