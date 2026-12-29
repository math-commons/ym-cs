import CrossSlab

/-!
# The transfer estimate without commutation

R reads out the trial coordinates. Only the complement of its kernel
needs finite dimension. The two projections resolve the kernel.
-/

set_option autoImplicit false
noncomputable section
open Filter Finset Real
open scoped Topology ComplexConjugate Classical
namespace YMCS.Five.Exterior.Slab
open Torus Torus.ShortTrace

variable {f h b q x y D M t s L : ℝ} {r n : ℕ}

open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {B : Type} [AddCommGroup B] [Module ℂ B]
variable {T Q S : E →L[ℂ] E} {R : E →ₗ[ℂ] B}

def Sym (A : E →L[ℂ] E) :=
  ∀ u v, ⟪A u,v⟫_ℂ = ⟪u,A v⟫_ℂ

structure Cuts (Q S : E →L[ℂ] E) (R : E →ₗ[ℂ] B) : Prop where
  fine : Sym Q
  coarse : Sym S
  qq : ∀ u, Q (Q u) = Q u
  ss : ∀ u, S (S u) = S u
  separate : ∀ u, Q (S u) = 0
  resolve : ∀ u, R u = 0 → Q u + S u = u

structure Estimates (T Q S : E →L[ℂ] E) (D f h b : ℝ) : Prop where
  fine : ‖Q.comp (T.comp Q)‖ ≤ D*f
  coarse : ‖S.comp (T.comp S)‖ ≤ D*h
  mixed : ‖Q.comp (T.comp S)‖ ≤ D*b

def Restricted (T : E →L[ℂ] E) (R : E →ₗ[ℂ] B) (q : ℝ) :=
  ∀ u, R u = 0 → Complex.re ⟪u,T u⟫_ℂ ≤ q * ‖u‖^2

lemma Cuts.norm (a : Cuts Q S R) (u : E) (z : R u = 0) :
    ‖Q u‖^2 + ‖S u‖^2 = ‖u‖^2 := by
  have p : ⟪Q u,S u⟫_ℂ = 0 := by rw [a.fine,a.separate,inner_zero_right]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ p
  rw [a.resolve u z] at h
  simpa only [sq] using h.symm

lemma mixed_bound (a : Sym Q) (v : ∀ u, Q (Q u) = Q u) (z : ∀ u, S (S u) = S u)
    (p : ‖Q.comp (T.comp S)‖ ≤ q) (u : E) :
    Complex.re ⟪Q u,T (S u)⟫_ℂ ≤ q * ‖Q u‖ * ‖S u‖ := by
  let A := Q.comp (T.comp S)
  have e : ⟪Q u,A (S u)⟫_ℂ = ⟪Q u,T (S u)⟫_ℂ := by
    change ⟪Q u,Q (T (S (S u)))⟫_ℂ = _
    rw [z,← a,v]
  rw [← e]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_right_comm q,mul_comm _ ‖Q u‖]
  exact mul_le_mul_of_nonneg_left ((A.le_opNorm _).trans
    (mul_le_mul_of_nonneg_right p (norm_nonneg _))) (norm_nonneg _)

lemma symmetric_real (a : Sym T) (u v : E) :
    Complex.re ⟪u,T v⟫_ℂ = Complex.re ⟪v,T u⟫_ℂ := by
  rw [← a]
  exact (Complex.conj_re _).symm.trans (congrArg Complex.re (inner_conj_symm _ _))

theorem slab_bound (c : Cuts Q S R) (a : Sym T) (d : 0 ≤ D) (z : Estimates T Q S D f h b) :
    Restricted T R (D * top f h b) := by
  intro u e
  have i := mixed_bound c.fine c.qq c.qq z.fine u
  have j := mixed_bound c.coarse c.ss c.ss z.coarse u
  have w := mixed_bound c.fine c.qq c.ss z.mixed u
  have g := mul_le_mul_of_nonneg_left (two_forms f h b ‖Q u‖ ‖S u‖) d
  rw [c.norm u e] at g
  conv_lhs => rw [← c.resolve u e]
  rw [map_add,inner_add_left,inner_add_right,inner_add_right,Complex.add_re,Complex.add_re,
    Complex.add_re,symmetric_real a (S u) (Q u)]
  linarith

end YMCS.Five.Exterior.Slab
