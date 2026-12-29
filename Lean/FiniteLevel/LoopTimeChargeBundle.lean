import LoopTimeChargeSpoke
/-!
# Normalization of the four affected columns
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

variable (e : (N 2).val = n+1)

variable (x : Base N)

def bundle (β t : ℝ) (b : Sample N) :=
  (spoke e x β t (x,0) b * spoke e x β t (previous x 0,0) b) *
  (spoke e x β t (x,1) b * spoke e x β t (previous x 1,1) b)

lemma bundle_eq (d : NoSelf N) (β t : ℝ) (b : Sample N) :
    bundle e x β t b =
      relative e β x t b * (Real.exp (-(4*(n+1)*fee β t)) : ℂ) := by
  have u : relative e β x t b = ∏ s, ∏ i, shiftFactor e x β t b s i := rfl
  have k : (Real.exp (-(4*(n+1)*fee β t)) : ℂ) =
      ∏ _ : Fin (n+1), (Real.exp (-fee β t) : ℂ)^4 := by
    rw [prod_const,card_univ,Fintype.card_fin,← Complex.ofReal_pow,← Complex.ofReal_pow,
      ← Real.exp_nat_mul,← Real.exp_nat_mul]
    push_cast
    congr 1
    ring
  rw [u,k,bundle]
  simp only [spoke,← prod_mul_distrib,combine e x d]
  apply prod_congr rfl
  intro i _
  ring

end Charge

#print axioms Charge.bundle_eq

end YMCS.Torus.WilsonLoop.Time
