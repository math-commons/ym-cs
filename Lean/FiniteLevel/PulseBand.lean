import PulseTrace
/-!
# A positive mixture of exponentials with uniformly bounded frequencies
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

namespace Pulse
open Charge
open scoped MatrixOrder Matrix.Norms.Operator
attribute [local instance] Strip.mENorm
open WilsonSlice (Mat)
variable {I J : Type} [Fintype I] [Fintype J]


structure Mix (I : Type) (D : ℝ) where
  w : I → ℝ
  z : I → ℝ
  nonnegative : ∀ i, 0 ≤ w i
  cap : ∀ i, |z i| ≤ D

variable {D : ℝ}
def Mix.eval (A : Mix I D) (x : ℂ) := ∑ i, (A.w i:ℂ)*Complex.exp (A.z i*x)

def Band (D : ℝ) (f : ℝ → ℂ) := ∃ (I : Type) (_ : Fintype I) (A : Mix I D),
    ∀ t : ℝ, f t = A.eval (angle t)

lemma from_matrix [DecidableEq I] {P : Mat I} (p : P.PosSemidef)
    {z : I → ℝ} (e : ∀ i, |z i| ≤ D) :
    Band D (fun t => trace (P * Charge.energy z (angle t))) := by
  let A : Mix I D := ⟨fun i => (P i i).re,z,
    fun _ => (Complex.nonneg_iff.mp p.diag_nonneg).1,e⟩
  refine ⟨I,inferInstance,A,fun t => ?_⟩
  simp only [Mix.eval,A,trace,diag_apply,Charge.energy,Matrix.mul_diagonal]
  refine sum_congr rfl fun i _ => ?_
  have v : (P i i).im = 0 := (Complex.nonneg_iff.mp p.diag_nonneg).2.symm
  rw [show ((P i i).re:ℂ) = P i i by apply Complex.ext <;> simp [v]]

lemma psd [DecidableEq I] {A B : Mat I} (p : A.PosSemidef) (q : B.PosSemidef)
    (v : Commute A B) (n : ℕ) : (B*A^n).PosSemidef := by
  rw [← Matrix.nonneg_iff_posSemidef]
  exact (v.pow_left n).symm.mul_nonneg (nonneg_iff_posSemidef.mpr q)
    (nonneg_iff_posSemidef.mpr (p.pow _))

#print axioms from_matrix
#print axioms psd

end Pulse
end YMCS.Torus.WilsonLoop.Time
