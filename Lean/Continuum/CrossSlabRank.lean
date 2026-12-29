import CrossSlabOp

/-!
# Exclusion above the trial rank

A combination of the first r+1 eigenvectors lies in the common kernel
of the trial coordinates. Zero eigenvalues need no logarithm.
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
variable {B : Type} [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
variable {T Q S : E →L[ℂ] E} {R : E →ₗ[ℂ] B}

variable {v : Fin (r+1) → E} {l : Fin (r+1) → ℝ}

lemma trial_kernel (a : Module.finrank ℂ B ≤ r) (R : E →ₗ[ℂ] B) (w : Orthonormal ℂ v) :
    ∃ c : Fin (r+1) → ℂ, R (∑ i, c i • v i) = 0 ∧ (∑ i, c i • v i) ≠ 0 := by
  have p : ¬ LinearIndependent ℂ (fun i => R (v i)) := by
    intro b
    have t := b.fintype_card_le_finrank
    rw [Fintype.card_fin] at t
    omega
  rw [Fintype.linearIndependent_iff] at p
  push Not at p
  obtain ⟨c,e,i,q⟩ := p
  refine ⟨c,by rw [map_sum]; simpa only [map_smul] using e,?_⟩
  intro d
  exact q (Fintype.linearIndependent_iff.mp w.linearIndependent c d i)

lemma ortho_combination (w : Orthonormal ℂ v) (c : Fin (r+1) → ℂ) :
    ‖∑ i, c i • v i‖^2 = ∑ i, Complex.normSq (c i) := by
  have m := congrArg Complex.re (w.inner_sum c c univ)
  rw [inner_self_eq_norm_sq_to_K] at m
  simpa only [Complex.re_sum,mul_comm (conj _),Complex.mul_conj,Complex.ofReal_re,
    RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow] using m

lemma eigen_combination (w : Orthonormal ℂ v) (c : Fin (r+1) → ℂ)
    (g : ∀ i, T (v i) = (l i:ℂ) • v i) :
    Complex.re ⟪∑ i, c i • v i,T (∑ i, c i • v i)⟫_ℂ =
      ∑ i, l i * Complex.normSq (c i) := by
  simp only [map_sum,map_smul,g,smul_smul,w.inner_sum,Complex.re_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_comm (c i),mul_left_comm,mul_comm (conj _),Complex.mul_conj,
    Complex.re_ofReal_mul,Complex.ofReal_re]

theorem minmax (a : Module.finrank ℂ B ≤ r) (m : Restricted T R q)
    (w : Orthonormal ℂ v) (g : ∀ i, T (v i) = (l i:ℂ) • v i)
    (u : ∀ i, x ≤ l i) : x ≤ q := by
  obtain ⟨c,h,j⟩ := trial_kernel a R w
  have y := m _ h
  rw [eigen_combination w c g] at y
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr j) 2)
  refine le_trans ?_ y
  rw [ortho_combination w,mul_sum]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (u i) (Complex.normSq_nonneg _)

theorem operator_contraction (a : Module.finrank ℂ B ≤ r) (c : Cuts Q S R)
    (sa : Sym T) (d : 0 ≤ D) (z : Estimates T Q S D f h b)
    (w : Orthonormal ℂ v) (g : ∀ i, T (v i) = (l i:ℂ) • v i)
    (u : ∀ i, x ≤ l i) (j : D ≤ L) (p : 0 ≤ f) : x ≤ L * top f h b :=
  (minmax a (slab_bound c sa d z) w g u).trans
    (mul_le_mul_of_nonneg_right j (top_nonneg p _ _))

end YMCS.Five.Exterior.Slab
