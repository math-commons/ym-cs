import CloverShellDot
/-! The local sine displacement is controlled by the relative plaquette loss, without expanding near the identity. -/
set_option autoImplicit false
noncomputable section
open Filter Finset MeasureTheory
open scoped Topology ComplexConjugate
namespace YMCS.Marked.Shell
open Torus Torus.Rigid Cyclic
open Stencil Replicas
variable {N M : Shape} {β a g R : ℝ} {k : ℤ} {n : ℕ}

variable {f h : Field N → ℂ} {L : Period} {t u v : ℝ}
open scoped Classical
variable {S T : Set (Site N)} {D : Field N → ℂ}
variable {B : Fin n → Set (Site N)} {F : Fin n → Field N → ℂ}
variable {δ ρ σ : ℝ} {x y z : Site N} {X : Samples n}
variable {J A : Set (Site N)} {C E : ℝ}
variable {ε : ℝ} {c : Fin n → Site N}
variable {l : Fin n} {b : Fin n → Site M} {w v' : Axis → ℤ}
variable {P Q : Tiles n → ℂ} {M₁ : Tiles 1 → ℂ}
variable {G μ : Fin n → Tiles 1 → ℂ}
variable {ι : Type*} {l₀ : Filter ι} {A : ι → Tiles n → ℂ} {e : Tiles n → ℝ}
open YMCS.Five.Exterior.Strip.Cutoff.Words.Band.Event.Density.Wilson (halfTrace half_bounds trace_pair continuous_half)
open Matrix
open scoped MatrixOrder ComplexOrder
variable {H I J' : Torus.Block}

lemma leaf_adjoint (A : SU) : (leafSine A)ᴴ = -leafSine A := by
  unfold leafSine
  rw [show (A⁻¹).val = A.valᴴ from rfl,conjTranspose_sub,conjTranspose_conjTranspose,neg_sub]

lemma leaf_pair (A B : SU) :
    dot (leafSine A) (leafSine B) = halfTrace (A⁻¹*B) - halfTrace A * halfTrace B := by
  rw [dot,leaf_adjoint,Matrix.neg_mul,trace_neg,sine_trace]
  simp only [Complex.neg_re,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im]
  norm_num
  ring

lemma leaf_square (A : SU) : dot (leafSine A) (leafSine A) = 1 - halfTrace A ^ 2 := by
  have e : halfTrace 1 = 1 := sub_eq_zero.mp loss_one |>.symm
  rw [leaf_pair,inv_mul_cancel,e,sq]

lemma leaf_bound (A : SU) : dot (leafSine A) (leafSine A) ≤ 2 * loss A := by
  rw [leaf_square,loss]
  linarith only [sq_nonneg (1-halfTrace A)]

lemma leaf_difference (A B : SU) :
    dot (leafSine A - leafSine B) (leafSine A - leafSine B) =
      2 * loss (A⁻¹ * B) - (halfTrace A - halfTrace B)^2 := by
  rw [dot_sub,dot_sub_r,dot_sub_r,dot_swap (leafSine B) (leafSine A),
    leaf_square,leaf_square,leaf_pair,loss]
  ring

lemma leaf_increment (A B : SU) :
    dot (leafSine A - leafSine B) (leafSine A - leafSine B) ≤ 2 * loss (A⁻¹ * B) := by
  rw [leaf_difference]
  exact sub_le_self _ (sq_nonneg _)

end YMCS.Marked.Shell
end
