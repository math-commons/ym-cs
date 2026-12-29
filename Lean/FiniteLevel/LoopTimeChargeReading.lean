import LoopTimeChargeMatch
/-!
# Polynomial moments and the rotated electric-flux correlation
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

variable {n k m : ℕ} {β : ℝ}

def reading (C : Spatial N) (s : Stamp N) (P : Polynomial ℂ) (U : Field N) : ℂ :=
  P.eval ((insertion C s).fn U)

def moment (β : ℝ) (k : ℤ) (C : Spatial N) (s t : Stamp N) (P Q : Polynomial ℂ) :=
  expectation β k (fun U => conj (reading C s P U) * reading C t Q U)

lemma reading_cont (C : Spatial N) (s : Stamp N) (P : Polynomial ℂ) :
    Continuous (reading C s P) := P.continuous.comp (insertion C s).cont

lemma rotated (e : ((N ∘ cycle) 2).val = n+1) (β : ℝ) (k m : ℕ) (s t : Stamp N) :
    moment β k (Spatial.winding N 1) s t (wilsonPoly m) (wilsonPoly m) =
      correlation e β k m (onAxis N t) (onAxis N s) := by
  have h : Continuous (fun U =>
      observable e (onAxis N t) m U * conj (observable e (onAxis N s) m U)) :=
    (obs_cont e _ _).mul (Complex.continuous_conj.comp (obs_cont e _ _))
  rw [correlation,cyclic_mean (N:=N) β k h,moment]
  apply congrArg
  funext U
  rw [observable_wind,observable_wind,matched,matched,mul_comm]
  rfl

end Charge

#print axioms Charge.reading_cont
#print axioms Charge.rotated

end YMCS.Torus.WilsonLoop.Time
