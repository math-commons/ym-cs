import CrossPhysicalDrops

/-!
# A positive transfer needs only two norm bounds when their sum suffices

The norm estimate for the off-diagonal block follows from positivity
of the full transfer. This also covers vanishing diagonal blocks.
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

open scoped ComplexOrder

lemma positive_diag (p : T.IsPositive) (x : E) : 0 ≤ Complex.re ⟪x,T x⟫_ℂ :=
  (Complex.nonneg_iff.mp (p.inner_nonneg_right x)).1

lemma positive_cross (p : T.IsPositive) (a : Sym T) (u v : E) :
    (Complex.re ⟪u,T v⟫_ℂ)^2 ≤ Complex.re ⟪u,T u⟫_ℂ * Complex.re ⟪v,T v⟫_ℂ := by
  have e (x : ℝ) : 0 ≤ Complex.re ⟪u,T u⟫_ℂ * (x*x) +
      2*Complex.re ⟪u,T v⟫_ℂ * x + Complex.re ⟪v,T v⟫_ℂ := by
    have d := positive_diag p ((x:ℂ) • u + v)
    simp only [map_add,map_smul,inner_add_left,inner_add_right,inner_smul_left,
      inner_smul_right,Complex.conj_ofReal,Complex.add_re,Complex.re_ofReal_mul,
      symmetric_real a v u] at d
    linarith
  have w := discrim_le_zero e
  unfold discrim at w
  linarith

lemma diagonal_operator (a : Sym Q) (p : ‖Q.comp (T.comp Q)‖ ≤ f) (u : E) :
    Complex.re ⟪Q u,T (Q u)⟫_ℂ ≤ f * ‖u‖ ^ 2 := by
  rw [a,sq,← mul_assoc,mul_comm f]
  refine (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (((Q.comp (T.comp Q)).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right p (norm_nonneg _))) (norm_nonneg _)

theorem mixing (p : T.IsPositive) (a : Sym T) (i : Sym Q) (j : Sym S)
    (c : 0 ≤ f) (d : 0 ≤ h) (u : ‖Q.comp (T.comp Q)‖ ≤ f) (v : ‖S.comp (T.comp S)‖ ≤ h) :
    ‖Q.comp (T.comp S)‖ ≤ √(f*h) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _)
  intro y
  let x := Q (T (S y))
  have g : Complex.re ⟪Q x,T (S y)⟫_ℂ = ‖x‖^2 := by
    rw [i]
    change Complex.re ⟪x,x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]
    simp only [RCLike.ofReal_eq_complex_ofReal,← Complex.ofReal_pow,Complex.ofReal_re]
  have l := (positive_cross p a (Q x) (S y)).trans
    (mul_le_mul (diagonal_operator i u x) (diagonal_operator j v y)
      (positive_diag p _) (by positivity))
  rw [g] at l
  change ‖x‖ ≤ √(f*h) * ‖y‖
  rcases (norm_nonneg x).eq_or_lt with k|k
  · rw [← k]; positivity
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  apply le_of_mul_le_mul_left _ (pow_pos k 2)
  nlinarith only [l]

theorem estimates_of_positive (p : T.IsPositive) (a : Sym T) (i : Sym Q) (j : Sym S)
    (z : 0 ≤ D) (c : 0 ≤ f) (d : 0 ≤ h)
    (u : ‖Q.comp (T.comp Q)‖ ≤ D*f) (v : ‖S.comp (T.comp S)‖ ≤ D*h) :
    Estimates T Q S D f h √(f*h) := by
  have g := mixing p a i j (mul_nonneg z c) (mul_nonneg z d) u v
  rw [show D*f*(D*h) = D^2*(f*h) by ring,sqrt_mul (sq_nonneg _),sqrt_sq z] at g
  exact ⟨u,v,g⟩

theorem simple_contraction (p : T.IsPositive) (a : Sym T) (e : Cuts Q S R)
    (z : 0 ≤ D) (c : 0 ≤ f) (d : 0 ≤ h)
    (u : ‖Q.comp (T.comp Q)‖ ≤ D*f) (v : ‖S.comp (T.comp S)‖ ≤ D*h) :
    Restricted T R (D*(f+h)) := by
  have g := estimates_of_positive p a e.fine e.coarse z c d u v
  intro x y
  exact (slab_bound e a z g x y).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (sum_suffices c d (Real.sq_sqrt (mul_nonneg c d)).le) z)
    (sq_nonneg _))

end YMCS.Five.Exterior.Slab
