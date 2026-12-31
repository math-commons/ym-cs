import ParityBlochFree
/-!
# Free propagator and spin blocks

Splitting off the spin indices before contracting the two vertices
fixes the trace convention used for the one-loop multiplier.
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

def block (A : Kernel L) (p r : Grid L) (c d : Color) : Spinor :=
  Matrix.of fun s t => A (p,c,s) (r,d,t)

lemma block_ext {A B : Kernel L} (h : ∀ p r c d, block A p r c d = block B p r c d) :
    A = B := by
  ext ⟨p,c,s⟩ ⟨r,d,t⟩
  exact congrArg (fun M : Spinor => M s t) (h p r c d)

lemma block_mul (A B : Kernel L) (p r : Grid L) (c d : Color) :
    block (A * B) p r c d = ∑ k, ∑ e, block A p k c e * block B k r e d := by
  ext s t
  simp only [block,Matrix.of_apply,Matrix.mul_apply,Fintype.sum_prod_type
    (α₁:=Grid L) (α₂:=Color × Spin),Fintype.sum_prod_type (α₁:=Color) (α₂:=Spin),
    Matrix.sum_apply]

lemma block_diagonal (F : Grid L → Spinor) (p r : Grid L) (c d : Color) :
    block (diagonal F) p r c d = if p = r then if c = d then F p else 0 else 0 := by
  ext s t
  simp only [block,diagonal,Matrix.of_apply]
  split_ifs <;> rfl

lemma diagonal_mul (F : Grid L → Spinor) (A : Kernel L) (p r : Grid L) (c d : Color) :
    block (diagonal F * A) p r c d = F p * block A p r c d := by
  simp only [block_mul,block_diagonal,ite_mul,zero_mul,sum_ite_irrel,sum_const_zero,
    sum_ite_eq,mem_univ,ite_true]

theorem diagonal_one (L : ℕ+) : diagonal (fun _ : Grid L => 1) = 1 := by
  ext ⟨p,c,s⟩ ⟨r,d,t⟩
  simp only [diagonal,Matrix.of_apply,Matrix.one_apply,Prod.mk.injEq]
  split_ifs <;> first | rfl | tauto

theorem transform_inverse (L : ℕ+) :
    transform (free (cube L))⁻¹ = diagonal (fun p => prop (q p)) := by
  have h : diagonal (fun p : Grid L => prop (q p)) * transform (free (cube L)) = 1 := by
    rw [transform_free,← diagonal_one]
    apply block_ext
    intro p r c d
    rw [diagonal_mul,block_diagonal,block_diagonal]
    split_ifs <;> first | exact (inverse_symbol (q p)).1 | exact mul_zero _
  conv_lhs => rw [← Matrix.one_mul (transform _),← h]
  rw [Matrix.mul_assoc,← transform_mul,Matrix.mul_nonsing_inv _ (free_unit _),
    transform_one,Matrix.mul_one]

theorem spin_trace (A : Kernel L) : A.trace = ∑ p, ∑ c, (block A p p c c).trace := by
  simp only [Matrix.trace,Matrix.diag_apply,block,Matrix.of_apply,
    Fintype.sum_prod_type (α₁:=Grid L) (α₂:=Color × Spin),
    Fintype.sum_prod_type (α₁:=Color) (α₂:=Spin)]

#print axioms block_mul
#print axioms diagonal_mul
#print axioms transform_inverse
#print axioms spin_trace
end YMCS.Curvature.Block.Wilson.Bloch
end
