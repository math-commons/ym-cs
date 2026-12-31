import ParityBlochWave
import ParityDiracVertex
/-!
# Square change of basis retaining the spin and color indices

The inverse contains the entire volume normalization. Each trace is
unchanged, including the multiplicity of the colors.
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

abbrev Index (L : ℕ+) := Grid L × Color × Spin
abbrev Kernel (L : ℕ+) := Matrix (Index L) (Index L) ℂ

def weight (L : ℕ+) : ℂ := ((L:ℂ)^3)⁻¹

def waves (L : ℕ+) : Matrix (State (cube L)) (Index L) ℂ :=
  Matrix.of fun x p => if x.2 = p.2 then ket p.1 x.1 else 0

def modes (L : ℕ+) : Matrix (Index L) (State (cube L)) ℂ :=
  Matrix.of fun p x => if p.2 = x.2 then bra p.1 x.1 * weight L else 0

theorem resolve (L : ℕ+) : waves L * modes L = 1 := by
  ext ⟨x,a⟩ ⟨y,b⟩
  simp only [Matrix.mul_apply,Fintype.sum_prod_type (α₁:=Grid L),waves,modes,Matrix.of_apply,
    ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true,Matrix.one_apply,Prod.mk.injEq]
  by_cases e : a = b
  · have h : (L:ℂ) ≠ 0 := by exact_mod_cast L.prop.ne'
    simp only [e,ite_true,← mul_assoc,← sum_mul,complete,and_true,ite_mul,zero_mul,weight,
      mul_inv_cancel₀ (pow_ne_zero 3 h)]
  simp [e]

theorem orthonormal (L : ℕ+) : modes L * waves L = 1 := by
  have e : Point L ≃ Grid L := Fintype.equivOfCardEq (by rw [grid_count]; simp [Grid]; ring)
  exact (Matrix.mul_eq_one_comm_of_equiv (e.prodCongr (Equiv.refl (Color × Spin)))).mp
    (resolve L)

def transform (A : Operator (cube L)) := modes L * A * waves L

theorem transform_mul (A B : Operator (cube L)) :
    transform (A * B) = transform A * transform B := by
  unfold transform
  rw [Matrix.mul_assoc (modes L * A),← Matrix.mul_assoc (waves L),
    ← Matrix.mul_assoc (waves L),resolve,Matrix.one_mul]
  simp only [Matrix.mul_assoc]

theorem transform_trace (A : Operator (cube L)) : (transform A).trace = A.trace := by
  rw [transform,Matrix.trace_mul_comm,← Matrix.mul_assoc,resolve,Matrix.one_mul]

theorem transform_one (L : ℕ+) : transform (1 : Operator (cube L)) = 1 := by
  rw [transform,Matrix.mul_one,orthonormal]

def element (p r : Grid L) (f : Point L → Point L → ℂ) :=
  ∑ x, ∑ y, bra p x * weight L * f x y * ket r y

theorem transform_entry (A : Operator (cube L)) (p r : Grid L) (a b : Color × Spin) :
    transform A (p,a) (r,b) = element p r (fun x y => A (x,a) (y,b)) := by
  rw [transform,Matrix.mul_assoc]
  simp only [Matrix.mul_apply,Fintype.sum_prod_type (α₁:=Point L),waves,modes,Matrix.of_apply,
    ite_mul,mul_ite,zero_mul,mul_zero,sum_ite_eq,sum_ite_eq',mem_univ,ite_true,element]
  simp only [mul_sum,mul_assoc]

#print axioms resolve
#print axioms orthonormal
#print axioms transform_mul
#print axioms transform_trace
#print axioms transform_entry
end YMCS.Curvature.Block.Wilson.Bloch
end
