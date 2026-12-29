import LoopTimeChargeAngles
/-!
# Entire extension of the charged matrix trace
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

def Hol (B : ℂ → Mat I) := ∀ i j, Differentiable ℂ (fun z => B z i j)

namespace Hol
variable {A B : ℂ → Mat I}

omit [Fintype I] in
lemma const (A : Mat I) : Hol (fun _ => A) := fun _ _ => differentiable_const _

lemma mul (a : Hol A) (b : Hol B) : Hol (fun z => A z * B z) := by
  intro i j
  simp only [Matrix.mul_apply]
  exact Differentiable.fun_sum (fun k _ => (a i k).mul (b k j))

lemma tr (a : Hol A) : Differentiable ℂ (fun z => trace (A z)) :=
  Differentiable.fun_sum (fun k _ => a k k)

variable [DecidableEq I]

lemma pow (a : Hol A) (n : ℕ) : Hol (fun z => A z^n) := by
  induction n with
  | zero => simp only [pow_zero]; exact const _
  | succ n ih => simp only [pow_succ]; exact ih.mul a

omit [Fintype I] in
lemma voltage (q : I → ℝ) : Hol (energy q) := by
  intro i j
  by_cases h : i = j
  · subst j
    simp only [energy,diagonal_apply_eq]
    fun_prop
  · simp only [energy,diagonal_apply_ne _ h]
    exact differentiable_const _

end Hol

lemma Form.entire [DecidableEq I] {D : ℝ} (F : Form I D) (m n : ℕ) :
    Differentiable ℂ (F.eval m n) := by
  have h := Hol.voltage F.q
  unfold Form.eval chain
  exact Differentiable.mul (by fun_prop)
    ((Hol.const F.P).mul (((h.mul (Hol.const F.A)).pow n).mul h)).tr

end Charge

#print axioms Charge.Hol.const
#print axioms Charge.Hol.mul
#print axioms Charge.Hol.tr
#print axioms Charge.Hol.pow
#print axioms Charge.Hol.voltage
#print axioms Charge.Form.entire

end YMCS.Torus.WilsonLoop.Time
