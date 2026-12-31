import ParityBlochColor
/-!
# The exact finite one-loop response with one Lie algebra component

The two fundamental colors have opposite charges. Their squared
charges add to two in the trace, independently of the factor of
three from summing clover components.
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

def insertion (A : LinkField L) (p r : Grid L) : Spinor :=
  ∑ i, amplitude A p r i • YMCS.Terminal.Band.vertex (middle (q p) (q r)) i

def current (A : LinkField L) (p r : Grid L) := prop (q p) * insertion A p r

theorem vertex_block (A : LinkField L) (p r : Grid L) (c d : Color) :
    block (transform (Wilson.vertex (cube L) (input A))) p r c d =
      factor c d • insertion A p r := by
  ext s t
  rw [block,Matrix.of_apply,transform_entry,Matrix.smul_apply,insertion,
    Matrix.sum_apply,smul_eq_mul]
  simp only [vertex_entry,directed_input]
  rw [element_neg,element_sum (f:=fun i x y => factor c d * leg A i s t x y),
    ← sum_neg_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  rw [element_scale,← mul_neg,leg_transfer,Matrix.smul_apply,smul_eq_mul]

def dressedVertex (A : LinkField L) :=
  (free (cube L))⁻¹ * Wilson.vertex (cube L) (input A)

theorem current_block (A : LinkField L) (p r : Grid L) (c d : Color) :
    block (transform (dressedVertex A)) p r c d = factor c d • current A p r := by
  rw [dressedVertex,transform_mul,transform_inverse,diagonal_mul,vertex_block,
    Matrix.mul_smul,current]

def loopTrace (A B : LinkField L) (p r : Grid L) :=
  (2:ℂ) * (current A p r * current B r p).trace

lemma sum_color (A B : LinkField L) (p r : Grid L) (c : Color) :
    (∑ d, (block (transform (dressedVertex A)) p r c d *
      block (transform (dressedVertex B)) r p d c).trace) =
        (current A p r * current B r p).trace := by
  rw [sum_eq_single_of_mem c (mem_univ _)]
  · have h : charge c * charge c = 1 := by unfold charge; split <;> norm_num
    rw [current_block,current_block,Matrix.smul_mul,Matrix.mul_smul,smul_smul,
      factor,if_pos rfl,h,one_smul]
  intro d _ e
  rw [current_block,factor,if_neg (Ne.symm e),zero_smul,Matrix.zero_mul,Matrix.trace_zero]

theorem double_trace (A B : LinkField L) :
    (dressedVertex A * dressedVertex B).trace = ∑ p, ∑ r, loopTrace A B p r := by
  rw [← transform_trace,transform_mul,spin_trace]
  apply sum_congr rfl
  intro p _
  simp only [block_mul,Matrix.trace_sum,sum_color]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat,loopTrace]

theorem finite_bubble (A B : LinkField L) :
    YMCS.Variation.D₂ odd 0 (input A) (input B) =
      -(∑ p, ∑ r, loopTrace A B p r).im := by
  rw [Wilson.bubble,← double_trace]
  rfl

#print axioms vertex_block
#print axioms current_block
#print axioms double_trace
#print axioms finite_bubble
end YMCS.Curvature.Block.Wilson.Bloch
end
