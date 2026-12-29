import LoopTimeChargeEdgeEntire
/-!
# Finite plaquette polynomials on the nonunitary contour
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

namespace Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]

open Plane
open Vacuum.Forest.Coupling
variable {n j k m : ℕ} {β : ℝ}

def facePoly (β : ℝ) (j : ℕ) (u : ℂ) :=
  (Real.exp (-(2*β)):ℂ) * (1 + β*(1+u)/j)^j

def faceExp (β : ℝ) (u : ℂ) := Complex.exp (β * (u-1))

lemma poly_agree (β : ℝ) (j : ℕ) (A : SU) :
    facePoly β j (half A) = plaquette β j A := by
  simp [facePoly,half,plaquette,shiftCost]

lemma poly_limit (β : ℝ) (u : ℂ) :
    Tendsto (fun j => facePoly β j u) atTop (𝓝 (faceExp β u)) := by
  have z := (Complex.tendsto_one_add_div_pow_exp (β * (1+u))).const_mul
    (Real.exp (-(2*β)):ℂ)
  rw [Complex.ofReal_exp,← Complex.exp_add] at z
  push_cast at z
  rw [show -(2*(β:ℂ))+β*(1+u) = β*(u-1) by ring] at z
  simpa only [facePoly,faceExp,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_mul,
    Complex.ofReal_ofNat] using z

lemma poly_sep {X : Type} [TopologicalSpace X] {F : ℂ → X → ℂ}
    (β : ℝ) (j : ℕ) (p : Separated F) :
    Separated (fun z x => facePoly β j (F z x)) := by
  have r (a : ℂ) : Separated (fun (_:ℂ) (_:X) => a) := Separated.const continuous_const
  simp only [facePoly,div_eq_mul_inv]
  exact (r _).mul (((r _).add (((r _).mul ((r _).add p)).mul (r _))).pow j)

end Charge

#print axioms Charge.poly_agree
#print axioms Charge.poly_limit
#print axioms Charge.poly_sep

end YMCS.Torus.WilsonLoop.Time
