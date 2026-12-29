import LoopTimeChargeEntry
/-!
# Exact winding charge picked up along the twisted line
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

variable {S : Type} [DecidableEq S] {x y : S}

lemma pin_power (x : S) (t : ℝ) (g : S → SU) (l : ℕ) :
    entry x (pin x t^l*g) = Complex.exp (l * angle t) * entry x g := by
  induction l with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,entry,pin_read,← entry,ih,← mul_assoc,
      ← Complex.exp_add,Nat.cast_succ,add_mul,one_mul,add_comm]

lemma pin_away (e : x ≠ y) (t : ℝ) (g : S → SU) (l : ℕ) :
    entry y (pin x t^l*g) = entry y g := by
  simp [entry,pin,e.symm]

lemma pair_shift (e : x ≠ y) (m l : ℕ) (t : ℝ) (g : S → SU) :
    Complex.exp ((m:ℂ) * l * angle t) * chargedPair x y m g =
      chargedPair x y m (pin x t^l*g) := by
  rw [chargedPair,chargedPair,pin_power,pin_away e,mul_pow,← Complex.exp_nat_mul,mul_assoc]
  ring

end Charge

#print axioms Charge.pin_power
#print axioms Charge.pin_away
#print axioms Charge.pair_shift

end YMCS.Torus.WilsonLoop.Time
