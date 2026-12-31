import ParityBlochResponse
import ParityMomentum
/-!
# Link-index multiplier, including relative phases

For a transfer in direction two the transverse 0,1 entry is exactly
the integrand of the signed slope calculation at the incoming mode.
This is a pointwise identity before averaging over fermion modes.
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

def turn (p r : Triple) (i : Axis) :=
  prop p * YMCS.Terminal.Band.vertex (middle p r) i

def multiplier (p r : Triple) (i j : Axis) :=
  offset p r i * offset r p j * (2 * (turn p r i * turn r p j).trace)

theorem loop_expand (A B : LinkField L) (p r : Grid L) :
    loopTrace A B p r = ∑ i, ∑ j,
      coeff p r (component A i) * coeff r p (component B j) *
        multiplier (q p) (q r) i j := by
  rw [loopTrace,current,current,insertion,insertion,Matrix.mul_sum]
  rw [Matrix.sum_mul,Matrix.trace_sum,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Matrix.mul_sum,Matrix.mul_sum,Matrix.trace_sum,mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [Matrix.mul_smul,Matrix.smul_mul,Matrix.trace_smul]
  simp only [smul_eq_mul,amplitude,multiplier,turn]
  ring

lemma midpoint_equal (p r : Triple) (i : Axis) (h : r i = p i) :
    offset p r i = 1 ∧ turn p r i = prop p * YMCS.Terminal.Band.vertex p i := by
  have a : middle p r i = p i := by rw [middle,h]; ring
  constructor
  · simp [offset,h,cis]
  · rw [turn,YMCS.Terminal.Band.link,YMCS.Terminal.Band.link,a]

theorem transverse_value (p : Triple) (t : ℝ) :
    multiplier p (YMCS.Terminal.Band.step p 2 t) 0 1 =
      YMCS.Terminal.Band.bubble p 0 2 1 t := by
  let r := YMCS.Terminal.Band.step p 2 t
  have x : r 0 = p 0 := by simp [r,YMCS.Terminal.Band.step,show (0:Fin 3) ≠ 2 by decide]
  have y : r 1 = p 1 := by simp [r,YMCS.Terminal.Band.step,show (1:Fin 3) ≠ 2 by decide]
  obtain ⟨a,b⟩ := midpoint_equal p r 0 x
  obtain ⟨c,d⟩ := midpoint_equal r p 1 y.symm
  change multiplier p r 0 1 = _
  rw [multiplier,a,b,c,d,one_mul,one_mul,YMCS.Terminal.Band.bubble,
    YMCS.Terminal.Band.link (i:=1) r,YMCS.Terminal.Band.link (i:=1) p,y]
  simp only [Matrix.mul_assoc,r]

#print axioms loop_expand
#print axioms transverse_value
end YMCS.Curvature.Block.Wilson.Bloch
end
