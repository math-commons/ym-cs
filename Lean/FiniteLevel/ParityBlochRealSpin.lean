import ParityBlochMultiplier
/-!
# A real expression for the trace of the two spin blocks
-/
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical ComplexConjugate
namespace YMCS.Curvature.Block.Wilson.Bloch
open YMCS.Torus YMCS.Terminal.Band
open YMCS.Marked.FiniteLevel.MixedUV.Axial
open YMCS.Marked.FiniteLevel.MixedUV.Axial.Fourier hiding Color
variable {L : ℕ+}

def dot3 (u v : Triple) := u 0 * v 0 + u 1 * v 1 + u 2 * v 2

lemma trace_two (a b : ℝ) (x y : Triple) :
    (rep a x * rep b y).trace = (2:ℂ) * ((a*b-dot3 x y:ℝ):ℂ) := by
  apply Complex.ext <;>
    simp [rep,dot3,Matrix.trace,Fin.sum_univ_two,Complex.mul_re,Complex.mul_im] <;> ring

def productPart (a : ℝ) (x : Triple) (b : ℝ) (z u y : Triple) (i j : Axis) :=
  scalarPart a x (u i) (axisPart y i) * scalarPart b z (u j) (axisPart y j) -
    dot3 (left a x (u i) (axisPart y i)) (left b z (u j) (axisPart y j))

def mass (p : Triple) := mag (even p) (sine p)

def spinPair (p r : Triple) (i j : Axis) :=
  2 * productPart (even p) (sine p) (even r) (sine r)
    (sine (middle p r)) (cosine (middle p r)) i j / (mass p * mass r)

lemma middle_swap (p r : Triple) : middle r p = middle p r := by
  funext i
  rw [middle,middle,add_comm]

theorem spin_trace_real (p r : Triple) (i j : Axis) :
    (turn p r i * turn r p j).trace = (spinPair p r i j:ℂ) := by
  rw [turn,turn,middle_swap p r]
  simp only [prop,YMCS.Terminal.Band.vertex,velocity,YMCS.Terminal.Band.form,Matrix.smul_mul,Matrix.mul_smul,
    Matrix.trace_smul,smul_eq_mul,trace_two]
  unfold spinPair mass productPart
  push_cast
  rw [div_eq_mul_inv,mul_inv_rev]
  ring

theorem spin_swap (p r : Triple) (i j : Axis) :
    spinPair r p j i = spinPair p r i j := by
  apply Complex.ofReal_injective
  rw [← spin_trace_real,← spin_trace_real,Matrix.trace_mul_comm]

#print axioms trace_two
#print axioms spin_trace_real
#print axioms spin_swap
end YMCS.Curvature.Block.Wilson.Bloch
end
