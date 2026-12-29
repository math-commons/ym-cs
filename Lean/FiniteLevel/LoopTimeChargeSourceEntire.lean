import LoopTimeChargeDirectRead
/-!
# Entire determinant response at polynomial and physical gauge weights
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

variable {x : Base N} (f : Probe x m)

def currentTest (k : ℕ) (z : ℂ) (b : Sample N) :=
  f.fn (loop e b) * spinTest e x z b ^ k

lemma current_sep (k : ℕ) : Separated (currentTest e f k) :=
  (Separated.const (f.type.cont.comp (loop_cont e))).mul ((spin_separated e x).pow k)

def polyDirect (β : ℝ) (j k : ℕ) (z : ℂ) :=
  ∫ b, ((polynomial β j b.1:ℂ) * currentTest e f k z b) ∂lawSample N

lemma polyDirect_entire (β : ℝ) (j k : ℕ) : Differentiable ℂ (polyDirect e f β j k) :=
  ((Separated.const (Complex.continuous_ofReal.comp ((polynomial_cont β j).comp continuous_fst))).mul
    (current_sep e f k)).entire _

def exactDirect (β : ℝ) (k : ℕ) (z : ℂ) :=
  ∫ b, ((Torus.gauge β b.1:ℂ) * currentTest e f k z b) ∂lawSample N

lemma exactDirect_entire (β : ℝ) (k : ℕ) : Differentiable ℂ (exactDirect e f β k) :=
  ((Separated.const (Complex.continuous_ofReal.comp ((gauge_continuous β).comp continuous_fst))).mul
    (current_sep e f k)).entire _

end Charge

#print axioms Charge.current_sep
#print axioms Charge.polyDirect_entire
#print axioms Charge.exactDirect_entire

end YMCS.Torus.WilsonLoop.Time
