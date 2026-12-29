import LoopTimeBarCut
/-!
# Reflection glues two open paths into a longer strip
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

open scoped NNReal InnerProductSpace
open Grid (Data)
open History
variable {S : Data}
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {φ : History → E}

namespace Bar
variable {i j k : Axis} {c : Cut N} {m n l : ℕ} {β : ℝ}

variable (c : Cut N)

def both (j : Axis) (x : Site N) (m n : ℕ) (U : Field N) :=
  trace (staple c.axis j U (c.image x) n * (staple c.axis j (c.mirror U) x m)⁻¹)

lemma cycle (X Y : SU) : trace (X * Y) = trace (Y * X) :=
  congrArg (· / 2) (Matrix.trace_mul_comm X.val Y.val)

lemma peel (a b g h : SU) :
    trace (g * (a⁻¹ * h * (b⁻¹)⁻¹)⁻¹) = trace (a * g * b⁻¹ * h⁻¹) := by
  rw [inv_inv,_root_.mul_inv_rev,_root_.mul_inv_rev,inv_inv,← mul_assoc,← mul_assoc,cycle]
  simp only [mul_assoc]

lemma grow (p : j ≠ c.axis) (x : Site N) (m n : ℕ) : both c j x (m+1) n =
    both c j (Torus.step x c.axis) m (n+1) := by
  have q : Torus.step (Torus.step x j) c.axis = Torus.step (Torus.step x c.axis) j := by
    unfold Torus.step
    abel
  funext U
  unfold both
  rw [staple.eq_2,staple.eq_2,c.normal,c.normal,q,c.image_step _ p,
    c.image_back]
  exact peel _ _ _ _

lemma glue (p : j ≠ c.axis) (β : ℝ) (l : ℕ) (x : Site N) (m n : ℕ) :
    (expectation β l (both c j x m n)).re = row β l c.axis j N (m+n) := by
  induction m generalizing x n with
  | zero =>
    rw [zero_add]
    have y : both c j x 0 n = closed c.axis j (c.image x) n := by
      funext U
      rw [both,closed,staple.eq_1,c.parallel _ _ p]
    rw [y,start]
  | succ m ih =>
    rw [grow c p,ih,show m+1+n=m+(n+1) by omega]

end Bar

#print axioms Bar.cycle
#print axioms Bar.peel
#print axioms Bar.grow
#print axioms Bar.glue

end YMCS.Torus.WilsonLoop.Time
