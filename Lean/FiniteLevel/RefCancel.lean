import RefBend
/-!
# Three measured rectangles remove two oriented length factors and one corner factor
-/
set_option autoImplicit false
noncomputable section
open Matrix MeasureTheory Filter Finset
open scoped Classical Topology ComplexConjugate
namespace YMCS.Torus.WilsonLoop.Time
open LatticePaths Vacuum
variable {N : Shape}
open Bridge YMCS.Marked.FiniteLevel.FiveBox SiteCut
open scoped ComplexOrder
open YMCS.Marked

namespace Reference
open Vacuum.Forest
variable {i j : Axis} {m n l s : ℕ} {β : ℝ}


structure Data where
  square : ℂ
  wide : ℂ
  tall : ℂ
  target : ℂ

namespace Data
variable (D : Data) (x y h : ℕ)

def numerator := D.target * D.square^(x+y) * (D.wide*D.tall)^h

def denominator := D.square^(3*h) * D.wide^x * D.tall^y

def normalized := D.numerator x y h / D.denominator x y h

def change (u v z : ℂ) : Data :=
  ⟨D.square*(u*v*z), D.wide*(u^2*v*z), D.tall*(u*v^2*z), D.target*(u^x*v^y*z^h)⟩

def common (x y h : ℕ) (u v z : ℂ) : ℂ :=
  (u*v*z)^(3*h)*(u^2*v*z)^x*(u*v^2*z)^y

lemma num_change (u v z : ℂ) :
    (D.change x y h u v z).numerator x y h = D.numerator x y h * common x y h u v z := by
  simp only [numerator,change,common,mul_pow,pow_add,pow_mul]
  ring

lemma den_change (u v z : ℂ) :
    (D.change x y h u v z).denominator x y h = D.denominator x y h * common x y h u v z := by
  simp only [denominator,change,common,mul_pow]
  ring

theorem invariant {u v z : ℂ} (a : u ≠ 0) (b : v ≠ 0) (c : z ≠ 0) :
    (D.change x y h u v z).normalized x y h = D.normalized x y h := by
  have e : common x y h u v z ≠ 0 := by
    unfold common
    exact mul_ne_zero
      (mul_ne_zero (pow_ne_zero _ (mul_ne_zero (mul_ne_zero a b) c))
        (pow_ne_zero _ (mul_ne_zero (mul_ne_zero (pow_ne_zero _ a) b) c)))
      (pow_ne_zero _ (mul_ne_zero (mul_ne_zero a (pow_ne_zero _ b)) c))
  rw [normalized,normalized,num_change,den_change,mul_div_mul_right _ _ e]

end Data

#print axioms Data.num_change
#print axioms Data.den_change
#print axioms Data.invariant

end Reference
end YMCS.Torus.WilsonLoop.Time
